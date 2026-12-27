"""Independent exact audit of the rank-three constants and all 2^15 signings."""
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter


def require(b):
    if not b:
        raise ArithmeticError("certificate check failed")


def constants():
    # Reconstruct by interpolation, avoiding floating point and the Lean tactics.
    low, high = Q('0.103'), Q('0.161')
    xmin, xmax = Q('0.349'), Q('0.39')
    s = Q(39, 50)
    b = 1-s
    line = lambda t: Q('0.29243') + Q('0.603')*t
    gap = 6*line(s/6)-(3-s)
    require(gap == Q('0.00492'))
    def poly(t, delta=0):
        return (line(t)-delta)*(b+3*t)-2*t*(1-t)
    A = (poly(1)+poly(-1))/2-poly(0)
    B = (poly(1)-poly(-1))/2
    require(A > 0 and 4*A*poly(0)-B*B > 0)
    require(poly(low, gap)>0 and poly(high, gap)>0 and poly(s/6, gap)<0)
    require(xmin < line(low)-gap and line(high)<xmax)
    require(low+xmin>Q('0.45') and high+xmax<Q('0.552'))
    r = Q('1.02')
    require(b+3*high <= 2*r*xmin)
    m = Q('0.15')
    for t in (2*low, 2*high):
        require(t/2-r*gap > m*(b+2*t))
    require(m*xmin*xmin>Q('0.13')**2)
    require(4*Q('0.13')**2 > Q('0.11')/2)
    require(max(2*Q('0.552')-1, 1-2*Q('0.45'))<Q('0.11'))
    # Compare quadratic coefficients for the positive-triangle test.
    for z in (-1, 0, 1):
        require((z-1)**2-4*m*m*(z-2*m)==(z-Q('0.79'))*(z-Q('1.3')))
    for x in (xmin, xmax):
        require(1/x**2 < Q('22.3')-40*x)
    lo, hi = 4*Q('1.3')+3*m, (6*Q('22.3')-40*(3-s))/8
    require(lo>hi)
    require(1/s < Q('1.132672')**2)
    print(f"s={s}  gap={gap}  total lower={lo}  upper={hi}  contradiction={lo-hi}")


def signings():
    E = list(combinations(range(6), 2))
    T = [sum(1 << E.index(e) for e in combinations(t, 2)) for t in combinations(range(6), 3)]
    all_packings = [a for a in combinations(T, 4)
                    if (a[0] | a[1] | a[2] | a[3]).bit_count()==12]
    require(len(all_packings)==30)
    counts = Counter()
    for neg in range(1 << 15):
        red = {t for t in T if not (t & neg).bit_count() % 2}
        if any(sum(bool(t & (1 << j)) for t in red) in (0, 4) for j in range(15)):
            continue
        n = sum(red.issuperset(p) for p in all_packings)
        require(n>0)
        counts[n]+=1
    require(sum(counts.values()) == 192*32)
    print(f"tested {1 << 15} signings, retained {sum(counts.values())}")
    print("counts by number of disjoint positive packings", dict(sorted(counts.items())))


if __name__ == "__main__":
    constants()
    signings()
