"""Upper bounds d(8) <= 56 and d(9) <= 72. See README.md for the proof.

Usage: python3 -B check.py
Rational dimension bounds reduce to integer arithmetic. A surviving path
is only a necessary condition for coverage, never a certificate for it.
"""
from functools import cache
from itertools import combinations_with_replacement


def charge(D, a, b, z):
    """Cost of extending a rational description of an echelon basis."""
    def one_side(A, B):
        free_A = sum(0 < i < A for i in D)
        free_B = sum(0 < i < B and (A+i <= z or A+i in D) for i in D)
        return free_A + free_B

    missing = z - sum(i < z for i in D)
    known = int(D == (4, 2, 1, 0) and z == 8)
    return min(missing - known, one_side(a, b), one_side(b, a))


def gap(D, z):
    """Return true if the gap argument rules z out."""
    return (len(D) >= 3 and D[1] < z < D[0] and
            2*D[2] < z and z-D[1] not in D)


def screen(m, r):
    """Return a dictionary of terminal outcomes and numbers of histories."""
    if m < 5 or r < m*m-m:
        raise ValueError("screen requires m >= 5, r >= m²−m")

    @cache
    def visit(D, cost, penultimate):
        # D is decreasing. All m gates must increase dimension.
        n = m+2-len(D)
        if D[0]*2**n < r or cost+n*(2*len(D)+n-5)+(m+2) < r+1:
            return 0, 0, 0
        dead, rank, live = 0, 0, 0
        for a, b in combinations_with_replacement(D[:-1], 2):
            lost = D.index(a) + D.index(b)
            if cost+n*(2*len(D)+n-5)+(m+2)-lost < r+1:
                continue
            if n == 1 and r not in D and (r > a+b or (r != a+b and a+b not in D)):
                continue
            options = (a+b,) if a+b not in D else range(1, a+b)
            for z in options:
                if n == 1 and r not in D and z != r:
                    continue
                if z in D or gap(D, z):
                    continue
                paid = cost + charge(D, a, b, z)
                E = tuple(sorted((*D, z), reverse=True))
                if n > 1:
                    remember = (z, cost) if n == 2 else ()
                    i, j, k = visit(E, paid, remember)
                    dead, rank, live = dead+i, rank+j, live+k
                    continue
                if r not in E or paid + sum(i <= r for i in E) < r+1:
                    continue
                x, prefix = penultimate
                if x == D[0] and x > r:
                    if a+b != x:
                        dead += 1
                        continue
                    if prefix + (4*(m-1)-6) + m < r+1:
                        rank += 1
                        continue
                live += 1
        return dead, rank, live

    result = visit((1, 0), 0, ())
    visit.cache_clear()
    return dict(zip(("unused", "rank", "remaining"), result))


if __name__ == "__main__":
    for m in (8, 9):
        for r in range(m*m-m, m*m+2):
            counts = screen(m, r)
            print(f"m={m} r={r}", *(f"{k}={v}" for k, v in counts.items()))
            if r > m*m-m and counts["remaining"]:
                raise ArithmeticError("surviving history above proposed bound")
