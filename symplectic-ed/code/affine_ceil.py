"""Exact rank checks for the joint symmetric and mirror sector at an independent diagonal.

Run from symplectic-ed with python-flint and a C++17 compiler:
    python3 -B code/affine_ceil.py

See AFFINE_CEIL.md for the transfer to independent complex parameters.
Neither the finite-field upper bound nor a point count at a residue datum
alone proves the complex upper bound. This check is external to Lean.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import platform
import resource
import subprocess
import sys
import time

import flint
from flint import nmod_mat as Mat, nmod_poly as Poly
import hilbert_boundary
import joint_affine
from projective import D, p


DEGREE = 96
IMAGINARY = 469
LOWER_DATUM = [944, 40, 569, 362, 233, 168, 480, 318]


def require(ok, problem):
    if not ok:
        raise ArithmeticError(problem)


class Joint:
    @staticmethod
    def basis(m):
        # Keep diagonal coordinates and the six edges in the upper block.
        b, tags, j, d = joint_affine.basis(m)
        use = [t for t, w in enumerate(tags) if w < 16]
        require(len(use) == 15 and use[0] == 0, "degree-one basis")
        for t in use:
            require(all(not b[t][u, v] for u in range(4) for v in range(4, 8)),
                    "off-block entry")
        return [b[t] for t in use], [tags[t] for t in use], j, d


def homogeneous_upper():
    """Compute a spanning list. All columns keep their sign character."""
    hilbert_boundary.SECTORS["joint"] = (Joint, None)
    data = hilbert_boundary.tables("joint", False)
    # Reuse only the unsaturated homogeneous step. Never impose z=1 or
    # delete a kernel of multiplication by z. No root search is involved.
    src = Path(__file__).with_name("joint_affine.cpp").read_text()
    src = src[:src.index("// z-columns are independent singletons")] + """
int main() {
  for (int i = 1; i < p; i++)
    for (int j = 1; j < p; j++)
      if ((i*j)%p == 1) inv[i] = j;
  int N;
  cin >> n >> N;
  assert(cin && n == 15 && N == 94);
  vars.resize(n);
  cu.resize(N);
  for (auto &a : vars) { cin >> a; assert(cin && 0 <= a && a < 16); }
  for (auto &a : cu) { cin >> a; assert(cin && 0 <= a && a < 16); }
  assert(vars[0] == 0);
  pr = vars;
  maps.resize(n, vector<R>(n));
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) {
    int l;
    cin >> l;
    assert(cin && 0 <= l && l <= N);
    maps[i][j].resize(l);
    for (auto &[k, a] : maps[i][j]) {
      cin >> k >> a;
      assert(cin && 0 <= k && k < N && 0 < a && a < p);
      assert(cu[k] == (vars[i]^vars[j]));
    }
  }
  for (int d = 2; d <= 96; d++) {
    cout << d << ' ' << cu.size() << ' ' << count(cu.begin(), cu.end(), 15) << endl;
    if (d < 96) step();
  }
}
"""
    cxx = os.getenv("CXX", "c++")
    print(subprocess.check_output([cxx, "--version"], text=True).splitlines()[0])
    print("Homogeneous upper test, p", p, "diagonal", D, flush=True)
    with TemporaryDirectory() as tmp:
        source = Path(tmp) / "homogeneous.cpp"
        binary = Path(tmp) / "homogeneous"
        source.write_text(src)
        subprocess.run([cxx, "-O3", "-std=c++17", str(source), "-o", str(binary)], check=True)
        out = subprocess.check_output([str(binary)], input=data, text=True)
    profile = [list(map(int, row.split())) for row in out.splitlines()]
    require([d for d, n, q in profile] == list(range(2, DEGREE + 1)), "degrees")
    require([q for d, n, q in profile[:3]] == [3, 13, 24], "initial character dimensions")
    require(all(q == 4*d + 8 for d, n, q in profile if d >= 5), "character dimensions")
    print("All-odd spanning list sizes, degrees 2 through 96", [q for d, n, q in profile])
    print("Degree", DEGREE, "total length of list", profile[-1][1],
          "all-odd length", profile[-1][2])


def plane(v):
    i = IMAGINARY
    return Mat([[1, -v], [i, i*v], [v, 1], [i*v, -i]], p)


def pencil(v):
    """A primitive solution of P U K + Q U L = U S with K,L,S symmetric."""
    u = plane(v)
    require((u.transpose()*u).rank() == 0, "isotropic plane")
    rows = [[0]*9 for _ in range(8)]
    for j in range(4):
        x, y = map(int, u.tolist()[j])
        for k, a in enumerate([LOWER_DATUM[j], LOWER_DATUM[j+4], -1]):
            rows[2*j][3*k:3*k+2] = [a*x, a*y]
            rows[2*j+1][3*k+1:3*k+3] = [a*x, a*y]
    mat = Mat(rows, p)
    basis, nullity = mat.nullspace()
    require(nullity == 1 and mat.rank() == 8 and (mat*basis).rank() == 0, "pencil rank")

    def block(r):
        x, y, z = [int(basis[r+j, 0]) for j in range(3)]
        return Mat([[x, y], [y, z]], p)

    return u, block(0), block(3)


def ratio(a):
    require(a[0, 0] and a[1, 1], "nonzero diagonal entries")
    return int(a[1, 1]/a[0, 0])


def pole_test(xi, v):
    t = Poly([0, 1], p)
    i = IMAGINARY
    rows = [(1+0*t, -t), (i+0*t, i*t), (t, 1+0*t), (i*t, -i+0*t)]
    coeff = [x+xi*y for x, y in zip(LOWER_DATUM, LOWER_DATUM[4:])]
    a, b, c = [sum(w*r[j]*r[k] for w, r in zip(coeff, rows))
               for j, k in [(0, 0), (0, 1), (1, 1)]]
    f = a*c - b*b
    require(not f(v) and f.derivative()(v), "simple root")
    u, k, el = pencil(v)
    q0 = Mat([[int(sum(int(u[r, j])*int(u[r, l])*LOWER_DATUM[4+r] for r in range(4)))
               for l in range(2)] for j in range(2)], p)
    require(q0.det() and k.det(), "pencil inverses")
    eye = Mat([[1, 0], [0, 1]], p)
    eig = el*k.inv() - xi*eye
    kernel, dim = eig.nullspace()
    require(dim == 1 and eig.rank() == 1, "one-dimensional eigenline")
    x = u*kernel
    a = u*k*u.transpose()
    require(x[0, 0] and x[1, 0] and a[2, 3], "detectable tangent")
    print("xi", xi % p, "v", v, "polynomial", f, "derivative", f.derivative()(v),
          "ratio", ratio(a))
    return ratio(a)


def boundary_lower():
    require(p == 1009 and (IMAGINARY**2+1) % p == 0, "residue field")
    require(len(set(LOWER_DATUM)) == 8, "distinct datum entries")
    print("Boundary open conditions, p", p, "diagonal", LOWER_DATUM)
    ratios = []
    for v in [2, 3]:
        u, k, _ = pencil(v)
        a = u*k*u.transpose()
        require(all(a[0, j] for j in [1, 2, 3]), "star")
        ratios.append(ratio(a))
    require(ratios[0] != ratios[1], "varying ratio")
    print("Curve ratios for v=2,3", ratios)
    plus = pole_test(IMAGINARY, 862)
    minus = pole_test(-IMAGINARY, 916)
    require(plus != minus, "tangent separation")
    print("Independent boundary classes", [3*(DEGREE-1), DEGREE-2, 2],
          "total", 4*DEGREE-3)


if __name__ == "__main__":
    start = time.monotonic()
    print("Python", sys.version.split()[0], platform.platform(), platform.machine(),
          "python-flint", flint.__version__)
    boundary_lower()
    homogeneous_upper()
    print("Elapsed seconds", time.monotonic()-start, "maxrss (Darwin bytes, Linux KiB)",
          "self", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
          "children", resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
