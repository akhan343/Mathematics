"""Exact implementation of RA17.Graph and RA17.Formula.

The recurrence exceeds practical memory. The core functions impose no cutoffs.
The CLI estimates growth unless --run is specified. Standard-library Python 3.10+.
"""
import argparse
from itertools import combinations, permutations
from math import factorial, prod


def caps(d, r, m):
    k = 2*r + 1
    falling = prod(range(d-k+1, d+1))
    return 4 + 2*k, (d*d+1)**2 + m*d**4 + (falling*factorial(k))**2


def step(D, H):
    return D+2*D*D, H+factorial(2*D)*((D+1)*H+1)**(2*D)


def scale(d, r, m):
    D, H = caps(d, r, m)
    D, H = D+2, H+2
    for _ in range((m+1)*d*d):
        D, H = step(D, H)
    return (D+1)*H+2


def mesh(d, r, m, S):
    D, H = caps(d, r, m)
    return 2*S*(D*H+1)


def parameters(d, r):
    S = (d*d+2)*(1+sum(scale(d, r, m) for m in range(d*d+1)))
    return S, mesh(d, r, d*d, S)


def words(n, N):
    """Stream integer vectors in [-N,N]^n without allocating an alphabet."""
    for code in range((2*N+1)**n):
        x = []
        for _ in range(n):
            code, rem = divmod(code, 2*N+1)
            x.append(rem-N)
        yield tuple(x)


def minors_norm(d, k, y):
    """Ordered minors. Enumerate increasing sets and multiply by (k!)²."""
    total = 0
    for I in combinations(range(d), k):
        for J in combinations(range(d), k):
            det = 0
            for p in permutations(J):
                inv = sum(a > b for i, a in enumerate(p) for b in p[i+1:])
                det += (-1)**inv * prod(y[d*i+j] for i, j in zip(I, p))
            total += det*det
    return total*factorial(k)**2


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def cost_num(d, r, N, y):
    k = 2*r+1
    q = max(4, 2*k)
    return (dot(y, y)-N*N)**2*N**(q-4) + minors_norm(d, k, y)*N**(q-2*k)


def test_row(d, r, S, N, rows):
    """Check the threshold for one tuple, N=mesh(d,r,len(rows),S)."""
    if S <= 0 or N != mesh(d, r, len(rows), S):
        raise ValueError("wrong denominator")
    if any(len(row) != d*d or any(type(x) is not int or abs(x) > N for x in row)
           for row in rows):
        raise ValueError("invalid grid row")
    q = max(4, 4*r+2)
    for y in words(d*d, N):
        residual = cost_num(d, r, N, y) + N**(q-4)*sum(dot(x, y)**2 for x in rows)
        if 2*S*residual <= N**q:
            return False
    return True


def witness(d, r, m):
    """Return m integer measurement matrices flattened as rows, or None."""
    S = scale(d, r, m)
    N = mesh(d, r, m, S)
    for data in words(d*d*m, N):
        rows = [data[i*d*d:(i+1)*d*d] for i in range(m)]
        if test_row(d, r, S, N, rows):
            return rows
    return None


def direct(d, r):
    return sum(witness(d, r, m) is None for m in range(d*d))


def target_list(d, r, S, N):
    return [y for y in words(d*d, N)
            if 2*S*cost_num(d, r, N, y) <= N**max(4, 4*r+2)]


def sieve(U, V, hit):
    """Return width, integer and decoded minimum. U and V are duplicate free."""
    width = len(U)+1
    B = 1 << width
    Z = 0
    for mask in range(1 << len(V)):
        T = [v for i, v in enumerate(V) if mask >> i & 1]
        a = sum(all(not hit(x, y) for y in T) for x in U)
        Z += (-1)**len(T)*(B+1)**a
    if Z == 0:
        return width, Z, None
    if Z < 0:
        raise ArithmeticError("inclusion-exclusion consistency failure")
    return width, Z, ((Z & -Z).bit_length()-1)//width


def graph(d, r):
    S, N = parameters(d, r)
    U = list(words(d*d, N))
    V = target_list(d, r, S, N)
    return sieve(U, V, lambda x, y: 2*S*dot(x, y)**2 > N**4)


def count(d, r):
    """Use proved short circuits on the two boundary families."""
    if d <= 2*r:
        return d*d
    if d == 2*r+1:
        return d*d-1
    return graph(d, r)[2]


def illustrate(d, r):
    D, H = caps(d, r, d*d)
    steps = (1+d*d)*d*d
    D, H = D+2, H+2
    print(f"Steps for m=d²: {steps}")
    for i in range(steps+1):
        print(f"step {i}, D={D}, H has {H.bit_length()} bits")
        if 2*D*H.bit_length() > 1000000:
            print("Stopping the size illustration before the next very large power.")
            print(f"Next H has at least {2*D*(H.bit_length()-1)+1} bits.")
            return
        D, H = step(D, H)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("d", type=int)
    ap.add_argument("r", type=int)
    ap.add_argument("--run", action="store_true", help="full formula, usually intractable")
    args = ap.parse_args()
    if not 1 <= args.r <= args.d//2:
        ap.error("need 1 ≤ r ≤ d/2")
    if args.run or args.d <= 2*args.r+1:
        print(count(args.d, args.r))
    else:
        illustrate(args.d, args.r)
