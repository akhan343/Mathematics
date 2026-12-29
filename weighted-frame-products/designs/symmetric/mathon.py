#!/usr/bin/env python3
"""Generate and verify Mathon's real symmetric conference core of order 441.

R. Mathon, Symmetric Conference Matrices of Order pq^2 + 1, Theorem 4.1,
Canad. J. Math. 30 (1978), 321-331. https://doi.org/10.4153/CJM-1978-029-1
For the block coordinates compare SageMath, MathonPseudocyclicStronglyRegularGraph,
https://github.com/sagemath/sage/blob/develop/src/sage/graphs/generators/families.py#L3715-L3851

Use t=2, p=9, q=7. The base graph on nine vertices is the 3 by 3 rook graph.
The Latin square is cyclic. We test adjacency directly on triples (u,x,y)
in Z/9 x F_7 x F_7 and then check the matrix independently by row products.
"""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path


Q = 441
SQUARES = {1, 2, 4}
NONSQUARES = {3, 5, 6}
SLOPES = (0, 2, 4, 1)  # 3^(2k) in F_7, indexed by k=1,2,3.


def edge(v, w):
    u, x, y = v
    a, b, c = w
    k = (a-u) % 9
    if k == 0:
        # Within a block, x must change. A nonzero change in y
        # must have the same quadratic character as the change in x.
        return x != b and (y == c or ((b-x)*(c-y)) % 7 in SQUARES)
    if k > 4:
        return edge(w, v)
    rook = (u//3 == a//3 or u%3 == a%3)
    if k == 4:
        entry = (c-x-1) % 7 in NONSQUARES
    else:
        entry = (c-y-SLOPES[k]*(x+b)) % 7 in SQUARES
    return rook == entry


def generate():
    vertices = list(product(range(9), range(7), range(7)))
    return "".join("".join("0" if v == w else "-" if edge(v, w) else "+"
                           for w in vertices) + "\n" for v in vertices).encode("ascii")


def verify(data):
    rows = data.decode("ascii").splitlines()
    if len(rows) != Q or any(len(r) != Q or set(r) - set("+-0") for r in rows):
        raise ValueError("Invalid dimensions or alphabet")
    m = [[{"+": 1, "-": -1, "0": 0}[x] for x in row] for row in rows]
    for i, row in enumerate(m):
        if sum(row) or row[i] or row.count(0) != 1:
            raise ValueError(("diagonal, support or row sum", i))
        for j in range(i+1):
            if row[j] != m[j][i]:
                raise ValueError(("asymmetry", i, j))
            if sum(a*b for a,b in zip(row, m[j])) != (Q-1 if i == j else -1):
                raise ValueError(("row product", i, j))


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--write", action="store_true", help="regenerate 441.txt")
    path = Path(__file__).with_name("441.txt")
    content = generate()
    verify(content)
    if parser.parse_args().write:
        path.write_bytes(content)
    if path.read_bytes() != content:
        raise ValueError("Stored 441.txt differs from the verified matrix")
    print("Verified symmetric core of order 441")
