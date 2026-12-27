"""Produce rational certificates for fixed positive weight series-parallel examples."""
import json
from fractions import Fraction as F
from pathlib import Path
from sys import argv


def transpose_kernel(b):
    # Eliminate the columns of b together with a record of row operations.
    n, r = len(b), len(b[0])
    m = [list(map(F, row)) + [F(i == j) for j in range(n)] for i, row in enumerate(b)]
    for c in range(r):
        p = next(k for k in range(c, n) if m[k][c])
        m[c], m[p] = m[p], m[c]
        m[c] = [t / m[c][c] for t in m[c]]
        for k in range(c + 1, n):
            m[k] = [v - m[k][c] * u for u, v in zip(m[c], m[k])]
    return list(zip(*(row[r:] for row in m[r:])))


def make(word, w):
    """Return B, l, and Q_T = a_T u_T u_T^t for x_T = diag(sqrt(l)) u_T."""
    n = len(w)
    if not word:
        if n != 2:
            raise ValueError("bad word length")
        return [[1], [1]], [F(1)] * 2, {
            frozenset([i]): [[w[i]] * 2] * 2 for i in range(2)
        }
    p = word[-1]
    if p == 'D':
        b, l, tests = make(word[:-1], w)
        res = {}
        for t, q in tests.items():
            h = [l[i] * (int(i in t) - w[i]) for i in range(n)]
            res[frozenset(range(n)) - t] = [[h[i] * a * h[j] for j, a in enumerate(row)]
                                            for i, row in enumerate(q)]
        return transpose_kernel(b), [1 / (a * z * (1-z)) for a, z in zip(l, w)], res
    v = w[:-1]
    v[p] += w[-1]
    b, l, tests = make(word[:-1], v)
    ix = list(range(n-1)) + [p]
    res = {}
    for t, q in tests.items():
        for j in ([p, n-1] if p in t else [None]):
            h = w[j] / v[p] if j is not None else 1
            s = (t - {p}) | {j} if j is not None else t
            res[s] = [[h * q[i][k] for k in ix] for i in ix]
    return b + [b[p]], l + [l[p]], res


def generate(name, ops, masses=None):
    n = 2 + sum(op != 'D' for op in ops)
    if masses is None:
        masses = [1] * n
    w = [F(z, sum(masses)) for z in masses]
    b, l, tests = make(ops, w)
    coeff = {','.join(map(str, sorted(t))): str(q[0][0]) for t, q in tests.items()}
    return dict(name=name, operations=ops, weights=list(map(str, w)), scales=list(map(str, l)),
                vectors=[list(map(str, row)) for row in b], multipliers=coeff)


def grow(r):
    ops = [0, 'D']
    for j in range(r-2):
        ops.extend([2*j, 'D', 3 + 2*j, 'D'])
    return ops


if __name__ == '__main__':
    data = [generate('one-exchange', grow(3)),
            generate('seven-edge', grow(4), [1,2,3,5,8,13,21]),
            generate('nine-edge', grow(5)),
            generate('three-paths', [0,'D',0,1,2,'D']),
            generate('mixed', [0,'D',2,2,'D',0,1,'D',1,'D',5],
                     [9,1,8,2,7,3,6,4,5])]
    payload = json.dumps(data, indent=2, sort_keys=True) + '\n'
    path = Path(__file__).resolve().parents[1] / 'certificates' / 'series' / 'examples.json'
    if '--check' in argv:
        if path.read_text() != payload:
            raise ValueError("certificate does not match")
        print("Series-parallel certificates match generator.")
    else:
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_text(payload)

