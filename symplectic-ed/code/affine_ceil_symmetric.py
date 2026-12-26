"""Exact checks for the symmetric critical sector with no opposite stabilizer.

Run from symplectic-ed with NumPy, python-flint and a C++17 compiler:
    python3 -B code/affine_ceil_symmetric.py

Read AFFINE_CEIL.md for the argument relating the two boundary tests and the
affine test. All arithmetic in this file is exact. A quadratic field array
has leading dimension two, representing a+b*r with r^2=11 over F_1009.
Integer matrix products reduce after contractions of length at most
twenty. Scalar factors, tensor products and sums stay within int64.
"""
from itertools import combinations, combinations_with_replacement
import json
import os
from pathlib import Path
import platform
import resource
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

import flint
from flint import nmod_mat as Mat
import numpy as np

from affine_ceil import require
import check_joint_affine as packets
import hilbert_boundary
import joint_affine
import projective
from projective import p


I = 469
DATA = Path(__file__).with_suffix(".json")
ORDINARY = [242, 808, 4, 15, 380, 956, 600, 439]


def q(x):
    x = np.asarray(x, dtype=np.int64) % p
    return np.stack((x, np.zeros_like(x)))


def mul(a, b):
    return np.stack((a[0]@b[0]+11*(a[1]@b[1]), a[0]@b[1]+a[1]@b[0])) % p


def times(a, b):
    return np.stack((a[0]*b[0]+11*(a[1]*b[1]), a[0]*b[1]+a[1]*b[0])) % p


def matrix(a):
    return Mat(np.block([[a[0], 11*a[1]], [a[1], a[0]]]).tolist(), p)


def rank(a):
    n = matrix(a).rank()
    require(n % 2 == 0, "quadratic field rank")
    return n//2


def kernel(a):
    """Columns span over the prime field and therefore over the extension."""
    z, r = matrix(a).nullspace()
    require(r % 2 == 0, "kernel dimension")
    k = np.asarray(z.tolist(), dtype=np.int64)[:, :r].reshape(2, -1, r)
    require(not np.any(mul(a, k)), "kernel verification")
    return k


def tr(a):
    return a.transpose(0, 2, 1)


def unit(j, k):
    o = np.zeros((8, 8), dtype=np.int64)
    o[j, k] = 1
    return o


def signed(y):
    """Change to the two eigenspaces, then multiply the cross blocks by i."""
    h = np.eye(4, dtype=np.int64)
    frame = q(np.block([[h, -I*h], [h, I*h]]))
    z = mul(mul(frame, y), tr(frame))
    z[:, :4, 4:] *= I
    z[:, 4:, :4] *= I
    return z % p


def rows(data):
    return np.stack([x.reshape(2, -1) for x in data], axis=1)


def basis(d):
    old = projective.D[:]
    try:
        projective.D[:] = d
        b, _, j, _ = joint_affine.basis(4)
    finally:
        projective.D[:] = old

    def arr(t):
        return np.asarray([[int(v) for v in row] for row in t.tolist()], dtype=np.int64)

    return np.stack([arr(x) for x in b[1:]]), q(arr(j))


def variations(y, active):
    """Infinitesimal orthogonal symplectic conjugations."""
    for j, k in combinations(active, 2):
        h = unit(j, k)-unit(k, j)+unit(j+4, k+4)-unit(k+4, j+4)
        yield (mul(q(h), y)-mul(y, q(h))) % p
    for j, k in combinations_with_replacement(active, 2):
        h = unit(j, k+4)+unit(k, j+4)-unit(j+4, k)-unit(k+4, j)
        yield (mul(q(h), y)-mul(y, q(h))) % p


def check(y, active, d, jmat, exceptional):
    m = len(active)
    require(not np.any(mul(mul(y, jmat), y)) and not np.any(mul(y, y)), "ordinary products")
    require(rank(y) == m and rank(np.concatenate([y, mul(jmat, y)], axis=2)) == m,
            "isotropic image stable under J")
    a = signed(y)
    r, s = rank(a[:, :4, :4]), rank(a[:, 4:, 4:])
    require(sorted([r, s]) == [m-2, 2], "block ranks")
    tangent = list(variations(y, active))
    require(rank(rows(tangent)) == m*m-r*s, "orbit rank")

    def pair(z):
        return np.diagonal(z, axis1=1, axis2=2) @ np.array(d, dtype=np.int64) % p

    require(all(not np.any(pair(t)) for t in tangent), "orbit constraints")
    indices = active+[k+4 for k in active]
    require(all(not np.any(y[:, k]) for k in range(8) if k not in indices), "omitted index")
    tang = tangent+[mul(mul(y, q(unit(j, k)+unit(k, j))), y)
                    for j, k in combinations_with_replacement(indices, 2)]
    f = rows([np.stack([pair(q) for q in variations(t, active)], axis=1) for t in tang])
    require(rank(f) == m*m-r*s, "constraint derivative")
    if exceptional:
        require(rank(a) == 3, "signed matrix rank")
        ker = kernel(a)
        g = rows([mul(mul(tr(ker), signed(t)), ker) for t in tang])
        require(rank(np.concatenate((f, g), axis=2)) == 13, "determinant derivative")


def ordinary(data):
    """Test degree-six classes on 23 full points and four singleton jets."""
    bb, jmat = basis(ORDINARY)
    vals, pairs, second = [], [], []
    for record in data:
        x = np.asarray(record, dtype=np.int64) % p
        y = np.einsum("ia,ajk->ijk", x, bb) % p
        active = [j for j in range(4) if np.any(y[:, [j,j+4], :])]
        check(y, active, ORDINARY, jmat, False)
        idx = len(vals)
        vals.append(x)
        if len(active) == 3:
            j = next(j for j in range(4) if j not in active)
            for k in [j, 4+j]:
                pairs.append((idx, len(vals)))
                vals.append(q(np.eye(20, dtype=np.int64)[k]))
            second.append(len(vals))
            pairs.append((idx, len(vals)))
            vals.append(q(np.zeros(20, dtype=np.int64)))
    require(len(data) == 27 and len(second) == 4, "number of points and jets")
    grid = np.stack(vals, axis=2)
    base = [a for a, b in pairs]
    slot = [b for a, b in pairs]

    def prod(a, b):
        # Per singleton use 1,x,y,x^2 with xy=0 and y^2=x^2.
        z = times(a, b)
        z[:, :, slot] = (times(a[:, :, base], b[:, :, slot]) +
                         times(a[:, :, slot], b[:, :, base]))
        for k in (1, 2):
            j = [s-k for s in second]
            z[:, :, second] += times(a[:, :, j], b[:, :, j])
        return z % p

    def span(a):
        # Return a spanning list in the two-component field representation.
        b, n = matrix(a).transpose().rref()
        return np.asarray(b.tolist()[:n], dtype=np.int64).reshape(n, 2, -1).transpose(1, 2, 0)

    cur = prod(grid[:, 8::2, :], grid[:, 9::2, :])
    for degree in range(2, 7):
        print("Ordinary boundary degree", degree, "evaluation rank", rank(cur))
        if degree == 6:
            break
        rows0 = tr(span(tr(cur)))
        cur = np.concatenate([prod(rows0, grid[:, k:k+1, :]) for k in range(8)], axis=1)
    require(rank(cur) == 35, "ordinary evaluations")


def exceptional(d, data):
    """Locate four extra functionals via the singular signed tensor."""
    bb, jmat = basis(d)
    ratios = set()
    for record in data:
        x = np.asarray(record, dtype=np.int64) % p
        y = np.einsum("ia,ajk->ijk", x, bb) % p
        check(y, list(range(4)), d, jmat, True)
        require(tuple(x[:, 0]) == (1, 0), "normalization")
        ratios.add(tuple(map(int, x[:, 2])))

        def derivative(b):
            h = mul(b, y)+mul(y, b)
            t = mul(mul(b, jmat), y)+mul(mul(y, jmat), b)
            return np.concatenate((t, mul(h, jmat)-mul(jmat, h)), axis=1) % p

        ker = kernel(tr(rows([derivative(q(t)) for t in bb])))
        require(ker.shape[2] == 6, "constrained tangent dimension three")
        found = False
        for k in range(6):
            z = np.einsum("ia,ajk->ijk", ker[:, :, k], bb) % p
            h = (mul(z, y)+mul(y, z)) % p
            for j, l in combinations(range(4), 2):
                if ((np.any(h[:, j, l]) and np.any(y[:, j, l+4])) or
                        (np.any(h[:, j, l+4]) and np.any(y[:, j, l]))):
                    found = True
        require(found, "detectable off-diagonal derivative")
    require(len(data) == len(ratios) == 4, "distinct diagonal ratios")
    print("Exceptional directions with signed rank 3, augmented rank 13, tangent dimension 3")
    print("Distinct ratios", sorted(ratios))


def affine():
    raw = json.loads(packets.FILE.read_text())
    require(raw["p"] == p and raw["diagonal"] == projective.D, "affine datum")
    data = raw["ranks"][3][0]
    mod = packets.poly(data["polynomial"])
    y = [packets.poly(a) for a in data["coordinates"]]
    a, edges = packets.unpack(4, range(8), y)
    blocks = [({0}, mod)]
    for x, tag in edges:
        nxt = []
        for tags, g in blocks:
            h = g.gcd(x)
            if h.degree():
                nxt.append((tags, h))
            if h.degree() < g.degree():
                nxt.append((tags | {c ^ tag for c in tags}, g // h))
        blocks = nxt
    f = packets.poly([1])
    for tags, g in blocks:
        if 16 in tags:
            f *= g
    require(f.degree() == 560 and f.gcd(f.derivative()).is_one(), "residue selector")
    a = [[x % f for x in row] for row in a]
    packets.residual(range(8), a, f)
    packets.nonsingular(list(packets.jacobian(range(8), a)), f)
    coords = [a[j][j] for j in range(8)]+[z % f for z, _ in edges]
    weights = [0]*8+[w for _, w in edges]
    detector = sum(coords[2*j]*coords[2*j+1] for j in range(4, 10)) % f
    require(detector.gcd(f).is_one(), "common detector")
    coeff = [735, 23, 749, 266, 479, 431, 40, 87]
    z = sum(c*t for c, t in zip(coeff, coords)) % f

    def row(g, h):
        return [int(h[j]) for j in range(g.degree())]

    def distinct(g):
        h = packets.poly([1])
        rows0 = []
        for _ in range(44):
            rows0.append(row(g, h))
            h = h*z % g
        return Mat(rows0, p).rank()

    require(distinct(f) == 43, "number of distinct linear values")
    for j in range(4):
        g = f
        for k in range(8, 20):
            if weights[k] & (1 << j):
                g = g.gcd(coords[k])
        require(g.degree() == 32 and distinct(g) == 4, "triple values")
        require(all(coords[k].gcd(g).is_one() for k in range(8, 20)
                    if not (weights[k] & (1 << j))), "triple support")
    g = f
    for k in range(8, 20):
        g = g // g.gcd(coords[k])
    require(g.degree() == 432 and distinct(g) == 27, "full support")
    print("Affine diagonal values", distinct(f), "full", distinct(g), "triples", 16)
    table = []
    for degree in range(2, 5):
        for word in combinations_with_replacement(range(20), degree):
            tag = 0
            for j in word:
                tag ^= weights[j]
            if tag != 16:
                continue
            h = packets.poly([1])
            for j in word:
                h = h*coords[j] % f
            table.append(row(f, h))
        print("Affine filtered degree", degree, "rank", Mat(table, p).rank())
    require(Mat(table, p).rank() == 43, "filtered rank")
    h = detector
    for _ in range(43):
        table.append(row(f, h))
        h = h*z % f
    require(Mat(table, p).rank() == 43, "same span as scaled powers")


def upper():
    data = hilbert_boundary.tables("symmetric", False)
    src = Path(__file__).with_name("joint_affine.cpp").read_text()
    src = src[:src.index("    while (sat())")] + """
    cout << d << ' ' << cu.size() << ' ' << count(cu.begin(),cu.end(),16) << endl;
    if (d == 6) return 0;
    step();
  }
  return 1;
}
"""
    cxx = os.getenv("CXX", "c++")
    print(subprocess.check_output([cxx, "--version"], text=True).splitlines()[0], flush=True)
    with TemporaryDirectory() as tmp:
        source = Path(tmp) / "symmetric.cpp"
        binary = Path(tmp) / "symmetric"
        source.write_text(src)
        subprocess.run([cxx, "-O3", "-std=c++17", str(source), "-o", str(binary)], check=True)
        out = subprocess.check_output([str(binary), "degree"], input=data, text=True)
    profile = [list(map(int, row.split())) for row in out.splitlines()]
    print("Homogeneous spanning lists (degree, entire, odd)", profile)
    require([d for d, n, q in profile] == list(range(2, 7)), "degrees")
    require([q for d, n, q in profile] == [3, 19, 53, 77, 82], "character dimensions")


if __name__ == "__main__":
    start = time.monotonic()
    print("Python", sys.version.split()[0], platform.platform(), platform.machine(),
          "python-flint", flint.__version__, "NumPy", np.__version__)
    require(p == 1009 and pow(11, (p-1)//2, p) == p-1 and (I*I+1) % p == 0, "field")
    doc = json.loads(DATA.read_text())
    ordinary(doc["ordinary"])
    exceptional(doc["exceptional_datum"], doc["exceptional"])
    affine()
    upper()
    print("Elapsed seconds", time.monotonic()-start, "maxrss (Darwin bytes, Linux KiB)",
          "self", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
          "children", resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
