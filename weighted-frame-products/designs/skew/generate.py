#!/usr/bin/env python3
"""Build and check signed skew-conference cores using integer arithmetic."""
from argparse import ArgumentParser
from pathlib import Path


ROOT = Path(__file__).resolve().parent

# Bit i records a negative sign in position i. See README.md for provenance.
ROWS = {
    9: (0xe2, 0x14c, 0x106, 0x102),
    13: (0x596, 0x152c, 0x1c0e, 0x1808),
    17: (0x364e, 0xa8ca, 0x1a01e, 0x5062),
    23: (0x17b216, 0x71428e, 0x6b81d6, 0x6f99f6),
    25: (0xc155f2, 0x1ce49ce, 0xfb037c, 0x10a4942),
    29: (0x362ae4e, 0x859e684, 0x1af807d6, 0x4c528c8),
    37: (0xf17e605c2, 0x18e84b7a38, 0x1e4c5aacbe, 0x1e4cdaadfe),
    39: (0x39f69063e, 0x7743b23db4, 0x7548c312ae, 0x6d2ac7e6fe),
    43: (0x35883a3ee52, 0x68d7c650996, 0x6ab0879193e, 0x7eb89f91d7e),
    47: (0x4351b2753de, 0x3c47752fb77e, 0x3c9375e04a4c, 0x8ed3e295e11),
    49: (0x8bc451d770ba, 0x251c5fe4ca96, 0x1f252cccc2d7e, 0x18250c0cc283e),
}


def spence(p):
    """Trace-2 relative difference set in F_(p^2), then Spence's four rows."""
    # p = 5 mod 8, so 2 is a nonsquare. Use r^2 = 2.
    m = (p+1)//2
    assert p % 8 == 5 and pow(2, (p-1)//2, p) == p-1
    for a in range(p):
        # Find an element a+r of full multiplicative order.
        x, y = 1, 0
        exponents = set()
        for k in range(p*p-1):
            if x == 1:
                exponents.add(k % (8*m))
            x, y = (a*x+2*y) % p, (x+a*y) % p
            if (x, y) == (1, 0):
                break
        if k == p*p-2:
            break
    else:
        raise ValueError(f"No generator found for p={p}")
    assert len(exponents) == p and 0 in exponents
    assert {(p*j) % (8*m) for j in exponents} == exponents
    both = exponents | {(j + p+1) % (8*m) for j in exponents}
    # CRT indexing by residue mod 8 and quotient coordinate mod m.
    data = {(j % 8, j % m) for j in both}
    return [[sign * (1 if (i, k) in data else -1) for k in range(m)]
            for i, sign in [(1,-1), (0,1), (2,1), (3,1)]]


def goethals_seidel(rows):
    """Cyclic row data for the Goethals-Seidel array. Reversal sends i to -i."""
    m = len(rows[0])
    assert rows[0][0] == 1 and all(rows[0][j] == -rows[0][-j] for j in range(1, m))
    for s in range(m):
        assert sum(row[k]*row[(k+s) % m] for row in rows
                   for k in range(m)) == (4*m if s == 0 else 0), (m,s)
    # Diagonal A, upper triangle BR,CR,DR,-D^tR,C^tR,-B^tR.
    upper = {(0,1): (1,1), (0,2): (2,1), (0,3): (3,1),
             (1,2): (3,-1), (1,3): (2,1), (2,3): (1,-1)}

    def entry(i,j):
        u,x = divmod(i,m)
        v,y = divmod(j,m)
        if u == v:
            return rows[0][(y-x) % m]
        r,sign = upper[min(u,v),max(u,v)]
        offset = -(x+y) if min(u,v) == 0 else x+y
        return (sign if u < v else -sign)*rows[r][offset % m]

    return [[entry(i,j) for j in range(4*m)] for i in range(4*m)]


def hadamard(q):
    if q == 183:
        h = hadamard(91)
        ht = list(zip(*h))
        return [r + r for r in h] + [[-x for x in r] + list(r) for r in ht]
    n = (q+1)//4
    if n in ROWS:
        return goethals_seidel([[1 - 2*((row >> k) & 1) for k in range(n)]
                               for row in ROWS[n]])
    return goethals_seidel(spence((q-1)//2))


def core(q):
    h = hadamard(q)
    signs = h[0]
    return [[signs[i]*h[i][j]*signs[j] if i != j else 0 for j in range(1,q+1)]
            for i in range(1,q+1)]


def verify(q, text):
    rows = text.splitlines()
    if len(rows) != q or any(len(r) != q or set(r) - set("+-0") for r in rows):
        raise ValueError(f"Invalid character or dimensions at order {q}")
    m = [[{"+":1, "-":-1, "0":0}[a] for a in row] for row in rows]
    for i, row in enumerate(m):
        if row[i] or sum(row):
            raise ValueError((q, "diagonal or row sum", i))
        for j in range(i+1):
            if m[j][i] != -row[j] or (j < i and not row[j]):
                raise ValueError((q, "skew support", i,j))
            if sum(a*b for a,b in zip(row,m[j])) != (q-1 if i == j else -1):
                raise ValueError((q, "dot product", i,j))


def main():
    parser = ArgumentParser()
    parser.add_argument("--write", action="store_true", help="regenerate matrices")
    parser.add_argument("orders", type=int, nargs="*")
    args = parser.parse_args()
    for q in args.orders or [35,51,67,75,91,99,115,123,147,155,171,183,187,195,203,219]:
        file = ROOT / f"{q}.txt"
        text = "".join("".join("0+-"[x] for x in row)+"\n" for row in core(q))
        verify(q,text)
        if args.write:
            file.write_bytes(text.encode("ascii"))
        stored = file.read_bytes()
        verify(q,stored.decode("ascii"))
        if stored != text.encode("ascii"):
            raise ValueError(f"Data disagree with generator at order {q}")
        print(f"verified {q}")


if __name__ == "__main__":
    main()
