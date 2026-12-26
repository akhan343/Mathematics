"""Exact checks for the mirror sector outside all signed-transpose loci.

Run from symplectic-ed with python-flint and a C++17 compiler:
    python3 -B code/affine_ceil_mirror.py

The upper transfer and the orbit lifting argument are in AFFINE_CEIL.md.
This program does not invoke Lean or assume a count for the whole fiber.
"""
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import platform
import resource
import subprocess
import sys
import time

import flint
from flint import nmod_mat as Mat
from affine_ceil import require
from flow_orbit_generate import seeds, m
import hilbert_boundary
import mirror_route_affine
from projective import p, D

# Entries in the basis of mirror_route_affine.py. These directions were
# discovered by taking coordinate multiplication ratios in the character
# space at infinity. The proof only needs the following direct checks.
DIRECTIONS = [
    [1, 782, 601, 676, 5, 616, 410, 47, 283, 446, 21, 73, 55, 303, -5, -23, -194, -497, 311, 375],
    [1, 241, 935, 442, 507, 216, 92, 691, 494, 280, 160, -250, 34, -23, -125, 309, 407, 377, 301, -93],
    [1, 180, 830, 398, 36, 771, 395, 255, 282, 62, 411, -50, 144, 484, -108, 323, 8, -391, -149, -223],
    [1, 72, 667, 683, 997, 565, 290, 100, 242, 431, 295, -427, 29, -271, -279, 428, 404, 191, -207, -117],
]


def col(x, k):
    return Mat([[r[k]] for r in x.tolist()], p)


def dot(x, y):
    return (x.transpose()*y)[0, 0]


def diag(a):
    return Mat([[int(i == j)*a[j] for j in range(4)] for i in range(4)], p)


def direction(coeff):
    basis, _, _, _ = mirror_route_affine.basis(4)
    require(len(coeff) == len(basis)-1, "number of coordinates")
    x = sum([a*z for a, z in zip(coeff, basis[1:])], Mat(8, 8, p))
    a = Mat([row[:4] for row in x.tolist()[:4]], p)
    b = Mat([row[4:] for row in x.tolist()[4:]], p)
    if (a*a.transpose()).rank() == 0:
        a, b = a.transpose(), b.transpose()
    require(a[0, 0] and a[0, 1]**2 != a[1, 0]**2, "nonzero detector")
    u, w = col(a*a.transpose(), 0), col(a, 0)
    inv = Mat([[u[k, 0], w[k, 0]] for k in range(2)], p).inv()

    def coords(y):
        r = inv*Mat(y.tolist()[:2], p)
        return col(r.transpose(), 0), col(r.transpose(), 1)

    l, c = coords(a)
    r, z = coords(b)
    rho = z[0, 0]/c[0, 0]
    require(z == rho*c and rho and c[0, 0], "radical row")
    require(a == u*l.transpose()+w*c.transpose(), "A decomposition")
    require(b == u*r.transpose()+rho*(w*c.transpose()), "B decomposition")
    zeroes = [(u, u), (u, w), (w, w), (l, r), (l, c), (r, c), (c, c)]
    require(all(not dot(x, y) for x, y in zeroes), "Gram zeroes")
    require(dot(l, l) and dot(l, l) == dot(r, r), "equal norms")
    left, right = diag(D), diag(D[4:])

    def orbits(y, v):
        s = left*y + right*v
        t = y*left + v*right
        return [h[i, j]-h[j, i] for h in (s, t) for i, j in combinations(range(4), 2)]

    require(not any(orbits(a, b)), "orbit equations")
    images = []
    for i, j in combinations(range(4), 2):
        g = Mat(4, 4, p)
        g[i, j], g[j, i] = 1, -1
        images.extend([(g*a, g*b), (a*g, b*g)])
    orbit = Mat([y.entries()+v.entries() for y, v in images], p).rank()
    images.append((Mat(4, 4, p), w*c.transpose()))
    jac = Mat([orbits(y, v) for y, v in images], p).rank()
    require(orbit == jac == 9, "orbit or Jacobian rank")
    ratio = int(a[1, 1]/a[0, 0])
    print("ratio", ratio, "rho", rho, "common norm", dot(l, l), "orbit rank", orbit,
          "Jacobian rank", jac)
    return ratio


def evaluations():
    # For each irreducible h the lifted representatives are indexed by roots
    # of h(t^2). Divide the odd evaluations by a fixed nonzero detector.
    # Each resultant ratio is even in t, leaving one row per root of h.
    packets = list(seeds(asymmetric=True))
    entries = []
    modulus = m.poly([1])
    for shift, h, f, x in packets:
        require(shift == 2 and f.degree() == 2*h.degree(), "selector degrees")
        require(f == m.poly([int(h[j//2]) if j%2 == 0 else 0 for j in range(f.degree()+1)]),
                "selector substitution")
        require((x[0][0]+shift-m.poly([0, 0, 1])) % f == 0, "separating entry")
        modulus *= h
        m.residual(list(range(8)), x, f)
        m.nonsingular(list(m.jacobian(list(range(8)), x)), f)
        cols = [x[i][i] for i in range(8)]
        weights = [0]*8
        for i, j in combinations(range(4), 2):
            for sgn in [1, -1]:
                cols.append((x[i][j]+sgn*x[j][i]) % f)
                weights.append((1 << i) ^ (1 << j) ^ ((sgn < 0) << 4))
        require(all(z.gcd(f).is_one() for z in cols[8:]), "edge support")
        g, inv, _ = (cols[8]*cols[9]).xgcd(f)
        require(g.is_one(), "detector inverse")
        entries.append((f, cols, inv))
    require(modulus.degree() == 20 and modulus.gcd(modulus.derivative()).is_one(),
            "separable selector")
    rows = []
    for degree in range(2, 6):
        for word in combinations_with_replacement(range(20), degree):
            tag = 0
            for i in word:
                tag ^= weights[i]
            if tag != 16:
                continue
            row = []
            for f, cols, inv in entries:
                z = inv
                for j in word:
                    z = z*cols[j] % f
                require(not any(z[j] for j in range(1, f.degree(), 2)), "even in t")
                row.extend(int(z[j]) for j in range(0, f.degree(), 2))
            rows.append(row)
        rank = Mat(rows, p).rank()
        print("Filtered degree", degree, "test words", len(rows), "rank", rank)
    require(rank == 20, "evaluation rank")


def homogeneous_upper():
    data = hilbert_boundary.tables("mirror", False)
    src = Path(__file__).with_name("joint_affine.cpp").read_text()
    src = src[:src.index("    while (sat())")] + """
    cout << d << ' ' << cu.size() << ' ' << count(cu.begin(),cu.end(),16) << endl;
    if (d == 7) return 0;
    step();
  }
  return 1;
}
"""
    cxx = os.getenv("CXX", "c++")
    print(subprocess.check_output([cxx, "--version"], text=True).splitlines()[0], flush=True)
    with TemporaryDirectory() as tmp:
        source = Path(tmp) / "mirror.cpp"
        binary = Path(tmp) / "mirror"
        source.write_text(src)
        subprocess.run([cxx, "-O3", "-std=c++17", str(source), "-o", str(binary)], check=True)
        out = subprocess.check_output([str(binary), "degree"], input=data, text=True)
    profile = [list(map(int, row.split())) for row in out.splitlines()]
    print("Homogeneous spanning lists (degree, entire, odd)", profile)
    require([d for d, n, q in profile] == list(range(2, 8)), "degrees")
    require([q for d, n, q in profile] == [1, 7, 17, 23, 24, 24], "character dimensions")


if __name__ == "__main__":
    start = time.monotonic()
    print("Python", sys.version.split()[0], platform.platform(), platform.machine(),
          "python-flint", flint.__version__)
    require(p == 1009 == m.P and D == m.D, "common residue input")
    print("Mirror test, p", p, "diagonal", D)
    require(len({direction(y) for y in DIRECTIONS}) == 4, "four distinct evaluations")
    evaluations()
    homogeneous_upper()
    print("Elapsed seconds", time.monotonic()-start, "maxrss (Darwin bytes, Linux KiB)",
          "self", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
          "children", resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
