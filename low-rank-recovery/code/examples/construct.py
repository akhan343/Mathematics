"""Generate integer RA-17 kernels and their trace-pairing measurements.

No numerical linear algebra. Each sparse matrix maps row-major indices to entries.
"""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations, product
import json
from math import comb, gcd, lcm
from pathlib import Path


def primitive(v):
    mult = lcm(*(x.denominator for x in v.values()))
    w = {i: int(x * mult) for i, x in v.items() if x}
    divisor = gcd(*w.values())
    return {i: x // divisor for i, x in w.items()}


def annihilator(B, length):
    """Solve B a = 0 exactly by Gauss-Jordan, clearing one vector at a time."""
    rows = [{i: Fraction(x) for i, x in row.items()} for row in B]
    pivots = []
    for j, row in enumerate(rows):
        if not row:
            raise ValueError("dependent kernel generators")
        col = min(row)
        pivots.append(col)
        rows[j] = u = {i: x / row[col] for i, x in row.items()}
        for l, w in enumerate(rows):
            if l != j and col in w:
                scale = w[col]
                for i, x in u.items():
                    w[i] = w.get(i, 0) - scale * x
                    if not w[i]:
                        del w[i]
    for f in sorted(set(range(length)) - set(pivots)):
        v = {f: Fraction(1)}
        for i, row in zip(pivots, rows):
            if f in row:
                v[i] = -row[f]
        yield primitive(v)


def diagonal(d, r):
    """Vandermonde measurements and consecutive finite differences."""
    A, B = [], []
    t = 2*r
    for h in range(2*d - 1):
        indices = [i*d + h-i for i in range(d) if 0 <= h-i < d]
        n = len(indices)
        for j in range(min(n, t)):
            A.append({a: (i+1)**j for i, a in enumerate(indices)})
        for s in range(n - t):
            B.append({indices[s+j]: (-1)**j * comb(t, j) for j in range(t+1)})
    return A, B


# The single-bit factors are I, X, Y and Z, where
# X exchanges the coordinates, Y e0=e1, Y e1=-e0, and Z=diag(1,-1).
BASE = ((), ('Y',), ('IY','YX','YZ'),
        ('IIY','IYX','YIZ','YXX','YZX','XYZ','ZYZ'))


def signed_tensor(word, d):
    """Kronecker product of 2-by-2 factors tensored with a final identity."""
    switch = sum(2**i for i, ch in enumerate(reversed(word)) if ch in 'XY')
    sign = sum(2**i for i, ch in enumerate(reversed(word)) if ch in 'YZ')
    u = d >> len(word)
    return {((j ^ switch)*u+k)*d+j*u+k: (-1)**((j & sign).bit_count())
            for j in range(2**len(word)) for k in range(u)}


def clifford(d):
    a = (d & -d).bit_length() - 1
    periods, rem = divmod(a, 4)
    words = list(BASE[rem])
    n = rem
    for _ in range(periods):
        words = ([w+'ZIII' for w in words] +
                 ['I'*n+'X'+w for w in BASE[3]] + ['I'*n+'YIII'])
        n += 4
    return [signed_tensor(w, d) for w in ['I'*n] + words]


def real_matrix(n, H, K, U, V):
    """Real form of (H+iK)z + (U+iV)conj(z), all input arrays integral."""
    blocks = [(0,0,H,U,1,1), (0,n,K,V,-1,1),
              (n,0,K,V,1,1), (n,n,H,U,1,-1)]
    return {(a+i)*2*n+b+j: v
            for a,b,L,R,s,t in blocks for i,j in product(range(n), repeat=2)
            if (v := s*L[i][j] + t*R[i][j])}


def zero(n):
    return [[0]*n for _ in range(n)]


def hermitian(n):
    O = zero(n)
    for i in range(n-1):
        H = zero(n)
        H[i][i], H[-1][-1] = 1, -1
        yield real_matrix(n, H,O,O,O)
    for i,j in combinations(range(n), 2):
        H, K = zero(n), zero(n)
        H[i][j] = H[j][i] = 1
        K[i][j], K[j][i] = 1, -1
        yield real_matrix(n, H,O,O,O)
        yield real_matrix(n, O,K,O,O)


def four():
    O = zero(2)
    U, V = [[0,1],[-1,0]], [[2,0],[0,2]]
    return list(hermitian(2)) + [
        real_matrix(2, O,O,U,V), real_matrix(2, O,O,[[-2,0],[0,-2]],U)]


def six():
    O = zero(3)
    I = [[int(i == j) for j in range(3)] for i in range(3)]
    B = list(hermitian(3)) + [real_matrix(3, O,I,O,O)]
    for h in range(4):
        b = [int(h == i) for i in range(3)]
        t = int(h == 3)
        x,y,z = b
        U = [[0,-z,y],[z,0,-x],[-y,x,0]]
        V = [[2*((3*b[i]-sum(b)-2*t) if i == j else (b[i]+b[j]-t))
              for j in range(3)] for i in range(3)]
        B.append(real_matrix(3, O,O,U,V))
        B.append(real_matrix(3, O,O,[[-v for v in row] for row in V],U))
    return B


def lifted(d):
    """Extend the 4-dimensional example by order-eight norm blocks."""
    result = []
    for B, L in zip(four(), clifford(8)):
        M = {(p//4)*d+p%4: x for p,x in B.items()}
        for a in range(4,d,8):
            M.update({(a+p//8)*d+a+p%8: x for p,x in L.items()})
        result.append(M)
    return result


def sos4():
    """Weighted squares for 2*(sum of squared 3-minors - 2*||x||^6)."""
    P, Q = range(3), range(3,5)
    for i in P:
        yield [1, [[2 if j in P else -13, *sorted([i,j,j])] for j in range(5)]]
    for w, u, v, z in [(3,P,Q,Q), (356,Q,Q,Q), (128,[2],Q,range(5))]:
        for m in product(u,v,z):
            yield [w, [[1,*sorted(m)]]]


def encode(matrices):
    return [sorted([i,v] for i,v in M.items() if v) for M in matrices]


def generate(kind, d, r):
    if not (d >= 2 and 1 <= r <= d//2):
        raise ValueError("invalid (d,r)")
    doc = dict(kind=kind, d=d, r=r)
    if kind == "diagonal":
        A, B = diagonal(d, r)
    else:
        if kind == "clifford" and 2*r < d:
            B = clifford(d)
        elif kind == "lift" and d % 8 == 4 and 2*r < d:
            B = lifted(d)
            doc["sos4"] = list(sos4())
        elif kind == "six" and (d,r) == (6,1):
            B = six()
        else:
            raise ValueError("incompatible family or dimensions")
        A = list(annihilator(B, d*d))
    doc.update(measurements=encode(A), basis=encode(B))
    return doc


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("kind", choices=("diagonal","clifford","six","lift"))
    cli.add_argument("d", type=int)
    cli.add_argument("r", type=int)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    args.output.write_text(json.dumps(generate(args.kind, args.d, args.r),
                                      separators=(',',':')) + '\n', encoding="utf8")
