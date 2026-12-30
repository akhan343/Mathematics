"""Metered arithmetic in the packed kernels. Run verify.py for independent oracles.

Arithmetic within index expressions and checking assertions is not metered.
No digit access, floor or integer quotient is used in the algorithms below.
"""
from fractions import Fraction as F


class Meter:
    def __init__(self):
        self.ops = 0
        self.cmp = 0
        self.packed_bits = 0

    def record(self, u):
        # Instrumentation only. This value is never used for algorithmic decisions.
        self.packed_bits = max(self.packed_bits, u.bit_length())

    def totals(self):
        return {"field": self.ops, "comparisons": self.cmp,
                "max_sampled_packed_bits": self.packed_bits}


def powers(m, n):
    x = [1]
    for _ in range(n):
        x.append(2 * x[-1])
        m.ops += 1
    return x


class Radix:
    """Represents q signed coefficients with |a_i| <= 2**w."""
    def __init__(self, m, q, w):
        self.m, self.q, self.w = m, q, w
        self.two = powers(m, w + 2)
        self.pad = self.two[w+1] + 1
        m.ops += 1
        self.base = self.two[w+2]
        self.weights = []
        x = 1
        for _ in range(q):
            self.weights.append(x)
            x = x * self.base
            m.ops += 1
        self.search = self.two[-2::-1]

    def pack(self, values):
        assert len(values) == self.q
        u = 0
        for x in reversed(values):
            u = u * self.base + x
            self.m.ops += 2
        self.m.record(u)
        return u

    def decode(self, u):
        m = self.m
        m.record(u)
        result = []
        for scale in reversed(self.weights):
            # Largest candidate <= u/scale + 2^w + 1/2, denominator cleared.
            t = u + u + self.pad * scale
            m.ops += 3
            h = 0
            for b in self.search:
                trial = h + b
                if (trial + trial) * scale <= t:
                    h = trial
                m.ops += 3
                m.cmp += 1
            digit = h - self.two[self.w]
            u -= digit * scale
            m.ops += 3
            result.append(digit)
            assert abs(digit) <= self.two[self.w]
        assert u == 0
        return result[::-1]

    def columns(self, A):
        return [self.pack(col) for col in zip(*A)]

    def apply(self, cols, v):
        assert len(cols) == len(v)
        dot = 0
        for a, b in zip(cols, v):
            dot += a * b
            self.m.ops += 2
        return self.decode(dot)

    def product(self, A, B):
        cols = self.columns(A)
        return [list(row) for row in zip(*(self.apply(cols, col) for col in zip(*B)))]


def walsh(m, x):
    y = x[:]
    stride = 1
    while stride < len(x):
        for start in range(0, len(x), 2*stride):
            for i in range(start, start+stride):
                j = i + stride
                y[i], y[j] = y[i] + y[j], y[i] - y[j]
                m.ops += 2
        stride *= 2
    return y


def moments(m, n, d, coordinates, signs, selection, ell, width):
    """Both integer Walsh moments, sharing the sparse prefix."""
    radix = Radix(m, len(selection), width)
    x = [0]*d
    for row, power in zip(selection, radix.weights):
        x[row] = power
    x = [a*b for a, b in zip(signs, walsh(m, x))]
    m.ops += n
    answer = []
    for step in range(1, 2*ell+2):
        v = [0]*n
        for i, j, a in coordinates:
            v[j] += a*x[i]
            m.ops += 2
        x = [0]*n
        for i, j, a in coordinates:
            x[i] += a*v[j]
            m.ops += 2
        if step >= 2*ell:
            y = walsh(m, [a*b for a, b in zip(signs, x)] + [0]*(d-n))
            m.ops += n
            answer.append([radix.decode(y[i]) for i in selection])
    return answer


class RoundedAction:
    """Preprocess D and apply trunc(D) to trunc(clip(y))."""
    def __init__(self, m, D, p):
        self.m = m
        self.p = p
        self.radix = Radix(m, len(D), 5*p)
        self.scale = self.radix.two[p]
        self.factor = F(1, self.radix.two[2*p])
        m.ops += 1
        self.search = self.radix.two[2*p::-1]
        self.cols = self.radix.columns([[self.truncate(x) for x in row] for row in D])

    def truncate(self, x):
        xneg = 0-x
        neg = (x < 0)
        magnitude = xneg if neg else x
        clipped = self.scale if magnitude > self.scale else magnitude
        scaled = clipped*self.scale
        self.m.ops += 2
        self.m.cmp += 2
        a = 0
        for b in self.search:
            t = a+b
            if t <= scaled:
                a = t
            self.m.ops += 1
            self.m.cmp += 1
        aneg = 0-a
        self.m.ops += 1
        return aneg if neg else a

    def apply(self, y):
        digits = self.radix.apply(self.cols, [self.truncate(x) for x in y])
        self.m.ops += len(digits)
        return [a*self.factor for a in digits]


def newton(m, K, p):
    """Rounded Newton--Schulz. Matrices are stored as common-scale numerators.

    Yields a snapshot at initialization, after each step, and at final rounding.
    Ties go to the larger value.
    """
    n = len(K)
    radix = Radix(m, n, 66*p+8)
    two = radix.two
    scale, scale2 = two[20*p], two[40*p]
    search = two[21*p+5::-1]
    offset = two[21*p+4]

    def nearest(v, denominator):
        # nearest(v/denominator) by comparison within the known signed range.
        rhs = v + v + pad_round * denominator
        m.ops += 3
        h = 0
        for b in search:
            trial = h+b
            if (trial+trial)*denominator <= rhs:
                h = trial
            m.ops += 3
            m.cmp += 1
        m.ops += 1
        return h-offset

    pad_round = two[21*p+5] + 1
    m.ops += 1
    E = [[nearest(a*scale, 1) for a in row] for row in K]
    m.ops += n*n
    X = [[two[19*p-1] if i == j else 0 for j in range(n)] for i in range(n)]
    yield X, scale
    for _ in range(4*p+4):
        Y = radix.product(X, radix.product(E, X))
        X = [[nearest((x+x)*scale2-y, scale2) for x, y in zip(u, v)]
             for u, v in zip(X, Y)]
        m.ops += 3*n*n
        yield X, scale
    yield [[nearest(x, two[19*p]) for x in row] for row in X], two[p]


def core_two(m, pair, shift, h, ell, denominator, exact=True):
    """Exact rescaling and 2x2 inverse for the small physical-solve diagnostic."""
    u = F(1, denominator*denominator)
    tau = F(1, powers(m, 2*shift)[-1]*h)
    m.ops += 4
    for _ in range(2*ell):
        u *= tau
        m.ops += 1
    v = u*tau
    m.ops += 1
    K = [[h*(int(i == j)+u*pair[0][i][j]+v*pair[1][i][j]) for j in range(2)]
         for i in range(2)]
    m.ops += 5*4
    if not exact:
        return K, None
    ((a, b), (c, d)) = K
    invdet = F(1, a*d-b*c)  # strictly positive on the tested SPD cores
    D = [[d*invdet, (0-b)*invdet], [(0-c)*invdet, a*invdet]]
    m.ops += 10
    return K, D


class Filter:
    """Single fixed-shift filter. The physical and truncated matrix coincide."""
    def __init__(self, m, n, d, coo, signs, selection, ell, h, denominator, D, p):
        self.m, self.n, self.d = m, n, d
        self.coo, self.signs, self.pick = coo, signs, selection
        self.ell = ell
        self.hinv = F(1, h)
        self.winv = F(1, denominator)
        m.ops += 2
        self.action = RoundedAction(m, D, p)

    def sparse(self, x, transpose=False):
        y = [0]*self.n
        if transpose:
            for i, j, a in self.coo:
                y[j] += a*x[i]
                self.m.ops += 2
        else:
            for i, j, a in self.coo:
                y[i] += a*x[j]
                self.m.ops += 2
        return y

    def high_power(self, x):
        for _ in range(self.ell):
            x = [a*self.hinv for a in self.sparse(self.sparse(x, True))]
            self.m.ops += self.n
        return x

    def apply(self, x):
        v = self.high_power(self.sparse(x))
        w = walsh(self.m, [s*a for s, a in zip(self.signs, v)]+[0]*(self.d-self.n))
        y = [w[i]*self.winv for i in self.pick]
        z = self.action.apply(y)
        u = [0]*self.d
        for i, a in zip(self.pick, z):
            u[i] = self.winv*a
        u = [s*a for s, a in zip(self.signs, walsh(self.m, u))]
        correction = self.sparse(self.high_power(u), True)
        self.m.ops += 2*(self.n + len(self.pick)) + 2*self.n
        return [(a-b)*self.hinv for a, b in zip(x, correction)]


def chebyshev(q, b, lo, hi, degree, check):
    """Fixed diagnostic degree. check is a read-only, unmetered observer."""
    m = q.m
    v = q.sparse(b, True)
    width = hi-lo
    c, e = (hi+lo)/width, 2/width
    dc, de = c+c, e+e
    m.ops += 6
    d0, d1 = 1, c
    t0 = [0]*q.n
    y = q.apply(v)
    check(v, y)
    t1 = [e*a for a in y]
    m.ops += q.n
    for _ in range(1, degree):
        gt = q.sparse(q.sparse(t1), True)
        arg = [d1*a-u for a, u in zip(v, gt)]
        y = q.apply(arg)
        check(arg, y)
        t0, t1 = t1, [dc*x+de*a-z for x, a, z in zip(t1, y, t0)]
        d0, d1 = d1, dc*d1-d0
        m.ops += 6*q.n+2
    m.ops += q.n
    return [a/d1 for a in t1]
