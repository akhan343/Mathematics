"""Recheck logged seven-parameter points by a different projection calculation.
Reads chart exponents as data. No cycle polynomials or floating point needed.
"""

import runpy
import re
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations, permutations
from collections import Counter
from math import prod

src = Path(__file__).resolve().parent
imported = runpy.run_path(str(src / "seven_audit.py"))
trial = imported["trial"]
charts = {c[0]: c[1:] for c in runpy.run_path(str(src / "seven.py"))["charts"]()}
v = range(6)


def reconstruct(G):
    # Any solution of the pentad signs can be normalized by sum(x)=1.
    # Reconstruct its x,u from the off-diagonal equation and the two sums.
    A = []
    for i, j in combinations(v, 2):
        a = [G[i][k] * G[k][j] if k not in (i, j) else 0 for k in v]
        b = [-G[i][j] if k in (i, j) else 0 for k in v]
        A.append(list(map(Q, a + b + [0])))
    A.extend(
        [list(map(Q, [1] * 6 + [0] * 6 + [1])), list(map(Q, [0] * 6 + [1] * 6 + [0]))]
    )
    r = 0
    for j in range(12):
        pivot = next((i for i in range(r, len(A)) if A[i][j]), None)
        if pivot is None:
            continue
        A[pivot], A[r] = A[r], A[pivot]
        A[r] = [q / A[r][j] for q in A[r]]
        for k in range(len(A)):
            if k != r and A[k][j]:
                A[k] = [s - A[k][j] * t for s, t in zip(A[k], A[r])]
        r += 1
    if any(row[-1] for row in A[r:]):
        return "inconsistent equations"
    if r != 12:
        raise ValueError("Not decided by the linear reconstruction")
    x = [row[-1] for row in A[:6]]
    h = [row[-1] for row in A[6:12]]
    if min(x) <= 0:
        return "nonpositive projection scale"
    diag = [h[i] ** 2 + x[i] * sum(x[j] * G[i][j] ** 2 for j in v if i != j) for i in v]
    if len(set(diag)) > 1:
        return "inconsistent diagonal"
    L = diag[0]
    if L * 16 >= 1:
        return "mass gap fails"
    if max(Q(0), max(s + t for s, t in zip(x, h))) ** 2 >= L:
        return "nonpositive weight"
    return None


def det(G, T):
    return sum(
        (-1) ** sum(a > b for a, b in combinations(p, 2))
        * prod(G[i][j] for i, j in zip(T, p))
        for p in permutations(T)
    )


def check(log):
    totals = Counter()
    for line in log.read_text().splitlines():
        if not line.startswith("trial "):
            continue
        match = re.search(r"chart \((\d+), (\d+), (\d+)\)", line)
        key = tuple(map(int, match.groups()))
        F, A, free, omitted, E, twist = charts[key]
        z = trial(E, free, omitted, twist, list(map(Q, line.split()[-7:])))
        G = [[Q(int(i == j)) for j in v] for i in v]
        for (i, j), u in zip(combinations(v, 2), z):
            G[i][j] = G[j][i] = u
        ds = [det(G, T) for T in combinations(v, 3)]
        if any(ds[j] != 0 for j in F):
            raise ValueError("designated contact lost")
        reject = "positive determinant" if max(ds) > 0 else reconstruct(G)
        if not reject:
            raise ValueError("Candidate for separate examination: " + line)
        print(log.name, line.split()[1], key, reject)
        totals[reject] += 1
    if not totals or not log.read_text().splitlines()[-1].startswith("trials "):
        raise ValueError(log)
    print("Verified rejections", sum(totals.values()), dict(totals))


if __name__ == "__main__":
    for tag in ("search", "mass"):
        check(src.parent / "logs" / ("seven-" + tag + ".txt"))
