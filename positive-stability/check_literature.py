"""Small examples from the literature review, exact arithmetic, Python 3 only."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import prod


def square(a):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*a)] for row in a]


def minor(a, rows, cols):
    return sum((-1)**sum(i > j for i, j in combinations(p, 2))
               * prod(a[i][j] for i, j in zip(rows, p)) for p in permutations(cols))


def minima(a, full=False):
    for k in range(1, len(a)+1):
        sets = list(combinations(range(len(a)), k))
        yield min(minor(a, i, j) for i in sets for j in (sets if full else [i]))


def characteristic(a):
    # Coefficients of det(xI - a), in descending order.
    return [(-1)**k * sum(minor(a, s, s) for s in combinations(range(len(a)), k))
            for k in range(len(a)+1)]


def spectral_check(name, a, b, trace, norm_sq):
    # Spectrum a,b,z,conj(z). The last two roots are strictly nonreal.
    assert a > 0 and b > 0 and trace < 0 and trace**2 < 4*norm_sq
    for power in [1, 2]:
        coeffs = [a+b+trace, a*b+(a+b)*trace+norm_sq,
                  a*b*trace+(a+b)*norm_sq, a*b*norm_sq]
        print(name, power, ' '.join(map(str, coeffs)))
        assert min(coeffs) > 0
        a, b, trace, norm_sq = a*a, b*b, trace*trace-2*norm_sq, norm_sq*norm_sq


def xie():
    # Wei Xie, arXiv:2611.00096, Proposition 3.2, equation (3.2).
    x = [[10,47,14,6],[41,203,113,14],[74,367,223,34],[26,129,80,13]]
    assert minor(x, (0,3), (0,3)) == -26
    a = square(x)
    print('Xie X^2, all-minor minima', list(minima(a, True)))
    assert min(minima(a, True)) > 0
    assert characteristic(x) == [1,-449,6081,-4640,493]
    for i,t in enumerate([0,F(1,4),3,15,575]):
        assert (-1)**i * sum(c*t**(4-j) for j,c in enumerate(characteristic(x))) > 0


def kushel():
    # O. Y. Kushel, LAA 503 (2016), Example 15.
    a = [[6,-30,1,10],[1,2,1,10],[1,1,10,10],[10,10,10,100]]
    for i in range(4):
        tail = [row[i:] for row in a[i:]]
        mins = list(minima(tail))+list(minima(square(tail)))
        print('Kushel, order', 4-i, 'minima in A and A^2', mins)
        assert min(mins) > 0
    lead = [row[:2] for row in a[:2]]
    assert square(lead)[1][1] == -26
    scaled = a[:2]+[[F(v,100) for v in row] for row in a[2:]]
    assert sum(row[i] for i,row in enumerate(square(scaled))) < 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable all checks')
    spectral_check('HK, Lemma 6.7', F(3,4), F(3,4), -1, 1)
    spectral_check('EACA, p. 156', 19, 16, F(-360,29), F(180**2+24**2*154,29**2))
    xie()
    kushel()
