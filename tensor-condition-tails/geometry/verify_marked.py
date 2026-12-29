"""Independent row-echelon and incidence checks for a marked conormal witness.

No import from discovery. Vectorization has the second index varying fastest.
Position 0 in normals represents distinguished label 1. Label 2 has the same
normal, and is the one unused label in the three coefficient relations.
"""
import json
from pathlib import Path
from math import isqrt


def require(ok, what):
    if not ok:
        raise ValueError(what)


P = 1009
require(all(P % i for i in range(2,isqrt(P)+1)), 'prime')


def width(rows, n):
    require(all(len(row) == n and all(type(a) is int for a in row) for row in rows), 'shape')


def rank(rows):
    # Modular elimination in reverse column order, storing just a triangular basis.
    basis = {}
    for row in rows:
        a = [x % P for x in row]
        for j in reversed(range(len(a))):
            if not a[j]:
                continue
            if j not in basis:
                basis[j] = a
                break
            b = basis[j]
            a = [(b[j]*x-a[j]*y) % P for x,y in zip(a,b)]
    return len(basis)


def xy(x,y):
    return [a*b for a in x for b in y]


def unit(m,j):
    return [int(i == j) for i in range(m)]


data = json.loads(Path(__file__).with_name('marked.json').read_text())
points = data['ordinary']
normals = data['normals']
require(len(points) == 62 and len(normals) == 63, 'cardinality')
width(normals,85)
width([x for x,y in points],5)
width([y for x,y in points],17)
S = [unit(85,0),[int(i in (1,17)) for i in range(85)]] + [xy(x,y) for x,y in points]
require(rank(S) == 64,'centre dimension')
for j, (x,y) in enumerate([(unit(5,0),unit(17,0))]+points):
    rows = S + [xy(unit(5,i),y) for i in range(5)] + [xy(x,unit(17,i)) for i in range(17)]
    if j == 0:
        rows.append(unit(85,18))
    require(rank(rows)==84,'quotient tangent dimension')
    h = normals[j]
    require(all(sum(a*b for a,b in zip(h,row)) % P == 0 for row in rows),'annihilation')
for j in (0,21,42):
    require(rank(normals[j:j+21])==21, 'conormal group')
print('5 x 17 x 61 rank 64. Centre rank 64, all 63 augmented ranks 84, group ranks 21 21 21.')
