"""Reduced-precision executable model of the Lean kernels.

The counter tracks Lean arithmetic/comparison slots. Array traversal, test
assertions, and inspection of counters are uncharged. All data remain exact.
"""
from fractions import Fraction as F

HALF = F(1, 2)


class Slots:
    def __init__(self):
        self.field = self.tests = self.clips = self.zero_peaks = self.calls = 0

    @property
    def ops(self):
        return self.field+self.tests

    def result(self):
        return dict(field=self.field, comparisons=self.tests, slots=self.ops,
                    clips=self.clips, zero_peaks=self.zero_peaks, calls=self.calls)


def power(m, multiplier, digits):
    a = 1
    for _ in range(digits):
        a = multiplier*a
        m.field += 1
    return a


def digit(m, precision, size, x):
    """Radix.digit and splitBits, with the recursion flattened into a loop."""
    scale = 4*size
    y = x+size+HALF
    a = 0
    m.field += 4
    for _ in range(precision+2):
        scale *= HALF
        m.field += 1
        m.tests += 1
        if scale <= y:
            y -= scale
            a += scale
            m.field += 2
    return a-size


def quantize(m, U, B, x):
    t = power(m, 2, B)
    h = power(m, 2, U+B)
    z = t*x
    v = min(h, max(-h, z))
    m.field += 2
    m.tests += 2
    m.clips += (v != z)  # Instrumentation only.
    return digit(m, U+B, h, v)


class Prepared:
    """One shared setup and any number of column actions, as in Radix."""
    def __init__(self, m, A, U, B, D):
        self.m, self.U, self.B = m, U, B
        self.r = len(A)
        self.width = D+2*(U+B+1)
        t = power(m, HALF, self.width+2)
        self.scalars = []
        for col in zip(*A):
            packed = 0
            for x in reversed(col):
                packed = quantize(m, U, B, x)+t*packed
                m.field += 2
            self.scalars.append(packed)

    def act(self, x):
        m = self.m
        m.calls += 1
        v = 0
        for a, b in zip(self.scalars, x):
            v += a*quantize(m, self.U, self.B, b)
            m.field += 2
        h = power(m, 2, self.width)
        digits = []
        for _ in range(self.r):
            z = digit(m, self.width, h, v)
            digits.append(z)
            v = (4*h)*(v-z)
            m.field += 3
        assert v == 0
        s = power(m, HALF, self.B)
        c = s*s
        m.field += 1+self.r
        return [c*d for d in digits]


def product(m, A, B, U, bits, D):
    w = Prepared(m, A, U, bits, D)
    return [list(row) for row in zip(*(w.act(col) for col in zip(*B)))]


def inverse_steps(m, K, p, U, bits):
    """RoundedInverse.iterate, with the internal precision and range supplied."""
    n = len(K)
    s = power(m, HALF, 4*p)
    X = [[s*int(i == j) for j in range(n)] for i in range(n)]
    m.field += n*n
    yield X
    for _ in range(8*p):
        Y = product(m, K, X, U, bits, 2*p)
        Z = product(m, X, Y, U, bits, 2*p)
        X = [[x+x-z for x, z in zip(u, v)] for u, v in zip(X, Z)]
        m.field += 2*n*n
        yield X


class Normal:
    """A sparse normal operator and normalized Woodbury callback.

    Take shift 1, F=I, J=A^T. Then K=2I+A A^T and Q=I-A^T K^{-1} A.
    """
    def __init__(self, m, coords, D, U, bits, dimension_bits):
        self.m = m
        self.n = len(D)
        self.coords = coords
        self.prepared = Prepared(m, D, U, bits, dimension_bits)

    def sparse(self, x, transpose=False):
        y = [0]*self.n
        for i, j, a in self.coords:
            if transpose:
                y[j] += a*x[i]
            else:
                y[i] += a*x[j]
            self.m.field += 2
        return y

    def g(self, x):
        return self.sparse(self.sparse(x), True)

    def q(self, x):
        m = self.m
        peak = 0
        for a in reversed(x):
            peak = max(max(a, -a), peak)
            m.field += 1
            m.tests += 2
        recip = F(1, peak) if peak else 0
        m.zero_peaks += (peak == 0)
        m.tests += 1
        m.field += 1+self.n   # reserve one division slot even at zero
        y = [recip*a for a in x]
        w = self.prepared.act(self.sparse(y))
        v = self.sparse(w, True)
        m.field += 3*self.n+1
        return [peak*(F(1, 1)*(a-b)) for a, b in zip(y, v)]


def solve(op, lo, hi, depth, y):
    """Doubling.solve. Scalar coefficients use the scheduled slot allowance."""
    m = op.m
    if depth == 0:
        v = op.q(y)
        m.field += op.n+3
        c = F(2, hi+lo)
        return [c*a for a in v]
    i = depth-1
    x = solve(op, lo, hi, i, y)
    z = op.g(x)
    t = solve(op, lo, hi, i, [a-b for a, b in zip(y, z)])
    s = (hi+lo)/(hi-lo)
    for _ in range(i):
        s = 2*s*s-1
    weight = 2*s*s/(2*s*s-1)
    m.field += 3*op.n+3*i+12
    return [weight*(a+b) for a, b in zip(x, t)]
