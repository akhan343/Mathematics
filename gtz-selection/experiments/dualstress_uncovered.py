"""Discharge twelve-contact angle systems with one uncovered pair.

The first pair variable is a real entry, not an angle. Arithmetic over the
remaining angles uses the Fourier routines of plucker2proof.py.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import plucker2proof as fourier
import plucker2faces as faces
from plucker2pentad import PENTA, HEXA


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def elimination(A):
    """Return integer Fourier expressions, with f,h scaled by 128."""
    n = 2*lcm(*(x.denominator for row in A for x in row))

    def angle(v):
        coefficients = [int(x*(n//2)) for x in v]
        coefficients[-1] += n//2
        out = Counter()
        for sign in (1, -1):
            q, r = divmod(sign*coefficients[-1], n)
            key = tuple(sign*x for x in coefficients[:-1]) + (r,)
            out[key] += (-1)**(q % 2)
        return {key: value for key, value in out.items() if value}

    def add(*terms):
        return fourier.collect(fourier.add(*terms), n)

    def mul(first, *terms):
        value = first
        for term in terms:
            value = fourier.collect(fourier.mul(value, term, n), n)
        return value

    entries = [angle(row) for row in A]

    def form(words):
        return add(*[(c, mul(*(entries[i] for i in mon))) for c, mon in words])

    def values(t):
        entries[0] = {(0,)*len(A[0]): 2*t}
        f = [add((4, form(words))) for words in PENTA]
        h = [form(words) for words in HEXA]
        S = add(*[(1, x) for x in f])
        # 4*128^2*L.  The entries are 2*G_ij.
        L = add((4, mul(h[0], h[0])),
                *[(1, mul(f[0], f[j+1], entries[j], entries[j])) for j in range(5)])
        B = add((1, S), (-4, f[5]), (-4, h[5]))
        return f, B, S, L

    f, B, S0, L0 = values(0)
    g, C, S1, L1 = values(1)
    if not S0 and not S1:
        return "zero sum", n, []
    Lm = values(-1)[-1]
    twice_a = add((1, L1), (1, Lm), (-2, L0))
    twice_b = add((1, L1), (-1, Lm))
    det = add((1, mul(twice_b, twice_b)), (-8, mul(twice_a, L0)))
    if not det:
        return "flat", n, []
    cert = [add((-1, f[0])), add((1, f[5]), (-1, g[5])),
            add((1, C), (-1, B)), add((1, mul(f[5], C)), (-1, mul(g[5], B)))]
    return "test", n, [det] + cert


def symmetry(A):
    """The signed involution (01)(23)(45), with the last pair negated."""
    for row, (i, j) in zip(A, faces.pairs):
        idx = faces.pairs.index(tuple(sorted((i ^ 1, j ^ 1))))
        sign = -1 if (i < 4) != (j < 4) else 1
        if row != tuple(sign*x for x in A[idx]):
            return False
    return True


def audit(case):
    """Run all checks on one tuple (number, family, strict, grid, affine)."""
    number, family, strict, grid, affine = case
    absent = [i for i in range(15) if not any(row[i] for row in grid)]
    require(absent == [0], (number, "uncovered pair"))
    require(affine[0][0] == 1 and not any(affine[0][1:])
            and all(row[0] == 0 for row in affine[1:]), (number, "free coordinate"))
    if symmetry(affine):
        return "signed involution", 0
    A = tuple(row[1:] for row in affine)
    # Ignore all omitted triples containing the free pair.
    skip = sum(1 << j for j, t in enumerate(faces.enc.triples) if t & 3 == 3)
    require(not strict[0] and not family & skip, (number, "unexpected incidence"))
    cells = list(faces.admissible(family | skip, strict, grid, A))
    if not cells:
        return "empty", 0
    mode, n, forms = elimination(A)
    if not forms:
        return mode, 0
    require(len(cells) == 1, (number, "cell count"))
    v = cells[0]
    if v == ((-1, 0), (-1, 1), (1, 1)):
        left, top, right = v
        mid = (Q(0), Q(1, 2))
        count = sum(fourier.segment(forms[0], n, tri)
                    for tri in ((left, top, mid), (top, mid, right)))
        return "discriminant", count
    require(v == ((-1, 0), (-1, 1), (0, 1)), (number, "cell shape"))
    # Every boundary edge is excluded by a strict pair comparison.
    for edge in combinations(faces.vertices(A, v), 2):
        require(any(a == b and abs(a) == 1 and needed
                    for a, b, needed in zip(*edge, strict)), "open triangle")
    # The second interpolated form is -f'_5. It is not identically zero,
    # so nonnegative Bernstein coefficients imply strict positivity inside.
    require(forms[2], "zero slope")
    return "affine signs", sum(fourier.segment(form, n, v) for form in forms[1:])


def main():
    from plucker2twelve import angle12
    cases = Counter()
    total = 0
    for k, data in enumerate(angle12()):
        _, _, grid, A = data
        if all(any(r[j] for r in grid) for j in range(15)):
            continue
        if not fourier.fourier(A)[2]:
            continue
        mode, n = audit((k,) + data)
        cases[mode] += 1
        total += n
        print(f"System {k:3d}  {mode:20s}  {n} terminal checks", flush=True)
    print(dict(cases), total)


if __name__ == '__main__':
    main()
