"""Exact rank regressions for the cyclic interpolation construction.

Run python3 geometry/check_cyclic.py in tensor-condition-tails.
Only the standard library is used. The small witnesses are evaluated
modulo primes verified by trial division, so every nonzero minor
corresponds to a nonzero integer minor. These checks are independent
of the proof for general sizes.
"""
from math import isqrt
from random import Random


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def rank(rows, field):
    pivots = {}
    for source in rows:
        a = [x % field for x in source]
        for j in range(len(a)):
            f = a[j]
            if not f:
                continue
            if j not in pivots:
                inv = pow(f, -1, field)
                pivots[j] = [x*inv % field for x in a]
                break
            a = [(x-f*y) % field for x, y in zip(a, pivots[j])]
    return len(pivots)


def cyclic(g):
    """Check I_j,T I_j via direct evaluation at 2g distinct nodes."""
    field = next(p for p in range(10000*g+1, 20000*g+1, g) if prime(p))
    for a in range(2, field):
        zeta = pow(a, (field-1)//g, field)
        if all(pow(zeta, i, field) != 1 for i in range(1, g)):
            break
    else:
        raise ValueError('primitive root')
    A = [pow(zeta, j, field) for j in range(g)]
    B = A[:]
    if g % 2 == 0:
        B[g//2:] = B[g//2+1:]+[B[g//2]]
        A[-1] *= 2
        B[-1] *= 2
    cols = []
    for j in range(g):
        vals = []
        for t in range(2*g):
            x = 1
            for i in range(g):
                if i != j:
                    x = x*(t-A[i]*B[j])*(t-A[j]*B[i]) % field
            vals.append(x)
        cols.extend([vals, [t*x % field for t, x in enumerate(vals)]])
    result = rank(cols, field)
    if result != 2*g:
        raise ValueError(('internal rank', g, field, result))
    return field


def cell(i, j, p, q):
    return [int(t == i*q+j) for t in range(p*q)]


def primal(g, p, q, distinguished):
    """Check common intersections without polynomials or annihilators.

    M is matrix space. The block columns of the tested matrix consist of
    a common unknown in M and a basis of S+T_j in the jth copy of M.
    Nullity equal to dim S says the only common vectors belong to S.
    """
    field = 1_000_003
    if not prime(field):
        raise ValueError(field)
    b = p+q-2
    h = (b+g-2)//(g-1)
    k = b+h
    r = p*q-k
    data = Random(g*1000000+p*1000+q)
    a, c = data.sample(range(1, field), p), data.sample(range(1, field), q)
    nodes = [x*y % field for x in a for y in c]
    if len(set(nodes)) != p*q:
        raise ValueError(('node collision', g, p, q))
    S = [cell(i, i, p, q) for i in range(g)]
    if distinguished:
        S.append(cell(g, 0, p, q))
        velocity = [data.randrange(field) for _ in range(q)]
    else:
        S.extend([cell(g, j, p, q) for j in (g, g+1)])
    for l in range(r-len(S)):
        S.append([pow(t, l, field) for t in nodes])
    zero = [0]*(p*q)
    cols = [cell(i, j, p, q)*g for i in range(p) for j in range(q)]
    for d in range(g):
        T = [cell(i, d, p, q) for i in range(p) if i != d and
             not (distinguished and d == 0 and i == g)]
        T.extend(cell(d, j, p, q) for j in range(q) if j != d)
        if distinguished and d == 0:
            T.append([0]*(g*q)+velocity+[0]*((p-g-1)*q))
        if len(T) != b:
            raise ValueError('tangent basis count')
        for v in S+T:
            cols.append(zero*d+v+zero*(g-d-1))
    result = rank(cols, field)
    if result != len(cols)-r:
        raise ValueError(('primal rank', g, p, q, r, distinguished, result))
    return r, result


if __name__ == '__main__':
    for g in range(3, 25):
        print('internal', g, 'prime', cyclic(g), 'rank', 2*g)
    for g, p, q in [(3,4,5), (3,5,7), (3,8,10), (4,5,6),
                    (4,5,8), (5,6,8), (6,7,8), (7,8,9)]:
        for kind in (False, True):
            r, value = primal(g, p, q, kind)
            print('direct', g, p, q, 'r', r, 'special' if kind else 'ordinary',
                  'rank', value)
