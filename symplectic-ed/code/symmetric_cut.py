"""Homogenized equations for the three negative signs of the symmetric cut.

The modular ranks give filtered upper bounds only.  No completeness claim.
Uses the common 32-variable diagonal slice and the commutation steps in
joint_affine.cpp.  Run from any directory with python-flint and a C++17 compiler.
"""
from itertools import combinations_with_replacement
from collections import Counter
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import platform
import resource
import subprocess
import sys
import time

import flint
from filtered import frame, M, p, require

CODE = Path(__file__).resolve().parent
MASK = 26  # isolated coordinate pair 2, mirror, transpose after dropping bit 0
EXPECTED = [(1, 1, 1, 0), (14, 14, 14, 12), (111, 111, 111, 100),
            (470, 470, 470, 444), (1118, 1118, 1118, 1012)]


def degree_two():
    basis, tags = frame()
    # Every weight has even parity in the four paired sign bits.
    weights = [0] + [t >> 1 for t in tags]  # first variable is z
    require(len(weights) == 33 and all((t & 15).bit_count() % 2 == 0 for t in tags),
            "sign labels")
    jmat, d = M(8, 8, p), M(8, 8, p)
    for i in range(8):
        jmat[i, i ^ 4] = 1 if i < 4 else -1
        d[i, i] = i + 1
    for b, tag in zip(basis, tags):
        require(b.transpose() == (-b if tag & 32 else b), "transpose")
        for i in range(8):
            for j in range(8):
                if b[i, j]:
                    sign = (1 << (i % 4)) ^ (1 << (j % 4))
                    require(tag & 31 == sign | (16 if (i ^ j) & 4 else 0), "paired signs")
    cols = list(combinations_with_replacement(range(33), 2))[::-1]

    def quad(x, z):
        a = (z*d-x).transpose()*x*jmat
        return x.transpose()*jmat*x - z*z*jmat + a + a.transpose()

    def equations(b):
        square = [quad(x, int(i == 0)) for i, x in enumerate(b)]
        return M([(square[i] if i == j else
                  quad(b[i]+b[j], int(i == 0))-square[i]-square[j]).entries()
                  for i, j in cols], p).transpose().tolist()

    basis = [M(8, 8, p)] + basis
    mat = M(equations(basis) + equations([a.transpose() for a in basis]), p)
    r, n = mat.rref()
    require(n == 95, "quadratic rank")
    piv = {next(j for j in range(len(cols)) if r[i, j]): i for i in range(n)}
    free = {j: k for k, j in enumerate(j for j in range(len(cols)) if j not in piv)}
    tags2 = [weights[i] ^ weights[j] for i, j in cols]
    out = StringIO()
    print(33, len(free), file=out)
    print(*weights, file=out)
    print(*(tags2[j] for j in free), file=out)
    for i in range(33):
        for j in range(33):
            k = cols.index(tuple(sorted((i, j))))
            if k in free:
                print(1, free[k], 1, file=out)
            else:
                pieces = [(v, -int(r[piv[k], t]) % p) for t, v in free.items() if r[piv[k], t]]
                require(all(tags2[t] == tags2[k] for t in free if r[piv[k], t]), "grading")
                print(len(pieces), *(a for pair in pieces for a in pair), file=out)
    wt = Counter(weights)
    require(tuple(wt[i] for i in range(32) if i & MASK == MASK) == EXPECTED[0], "linear counts")
    return out.getvalue()


def binary(tmp):
    # Only the final step can discard the other characters. No dehomogenization.
    src = (CODE / "joint_affine.cpp").read_text()
    src = (src[:src.index("// z-columns are independent singletons")] +
           src[src.index("int main("):src.index("    while (sat())")])
    src = src.replace("n <= 21", "n == 33")
    src = src.replace("assert(nx.size() <= 8000);", """
  assert(nx.size() <= 32000);
  if (last) { cu = std::move(nx); return; }
""", 1)
    src = src.replace("void step() {", "void step(bool last) {")
    src = src.replace("    Mat a(sz);", """
    if (last && (color & 26) != 26) continue;
    if (last) cerr << "block " << color << " product slots " << sz << endl;
    Mat a(sz);""", 1)
    src = src.replace("    auto tbl = a.back(nx, color);", """
    if (last) {
      cerr << "pivots " << a.rank << " free " << sz - a.rank
           << " CPU seconds " << double(clock()) / CLOCKS_PER_SEC << endl;
      nx.insert(nx.end(), sz-a.rank, color);
      continue;
    }
    auto tbl = a.back(nx, color);""", 1)
    src += """
    if (d == 2) assert(cu.size() == 466);
    if (d == 3) assert(cu.size() == 3571);
    if (d == 4) assert(cu.size() == 15188);
    for (int i = 0; i < 32; i++)
      if ((i & 26) == 26) cout << " " << count(cu.begin(), cu.end(), i);
    cout << endl;
    if (d == 5) return 0;
    step(d == 4);
  }
  return 1;
}
"""
    path = tmp / "homogeneous.cpp"
    path.write_text(src)
    exe = tmp / "homogeneous"
    compiler = os.getenv("CXX", "c++")
    print(subprocess.check_output([compiler, "--version"], text=True).splitlines()[0],
          flush=True)
    subprocess.run([compiler, "-std=c++17", "-O3", str(path), "-o", str(exe)], check=True)
    return exe


def run():
    start = time.monotonic()
    print(sys.version.split()[0], platform.system(), platform.machine(), "flint", flint.__version__)
    print("p =", p, "diagonal 1 through 8, colors 26 27 30 31")
    tables = degree_two()
    with TemporaryDirectory() as d:
        exe = binary(Path(d))
        proc = subprocess.run([str(exe), "homogeneous"], input=tables, text=True,
                              stdout=subprocess.PIPE, check=True)
    counts = [tuple(map(int, s.split())) for s in proc.stdout.splitlines()]
    require(counts == EXPECTED[1:], "degree counts")
    for degree, row in enumerate(EXPECTED, 1):
        print("through degree", degree, row, "total", sum(row))
    print("Degree-five excess over the target allowance:", sum(counts[-1])-3652)
    print("No test of stabilization or saturation.")
    print("seconds", round(time.monotonic()-start, 2),
          "maxrss of children", resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)


if __name__ == "__main__":
    run()
