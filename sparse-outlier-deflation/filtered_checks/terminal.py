"""Metered scalar kernels for the filtered terminal experiment.

Only coordinate lists, small dense matrices, Walsh butterflies, and scalars
are used here. Dense reference computations are isolated in reference.py.
"""
from fractions import Fraction
from math import isfinite, isqrt


class Meter:
    def __init__(self, kind=Fraction):
        self.kind = kind
        self.zero, self.one = kind(0), kind(1)
        self.counts = dict(add=0, sub=0, mul=0, div=0)

    def clear(self):
        for name in self.counts:
            self.counts[name] = 0

    def book(self, name, z):
        self.counts[name] += 1
        if self.kind is float and not isfinite(z):
            raise OverflowError("nonfinite intermediate")
        return z

    def add(self, x, y):
        return self.book("add", x+y)

    def sub(self, x, y):
        return self.book("sub", x-y)

    def mul(self, x, y):
        return self.book("mul", x*y)

    def div(self, x, y):
        if y == 0:
            raise ZeroDivisionError("zero pivot or breakdown")
        return self.book("div", x/y)

    def basis(self, d, i):
        return [self.one if j == i else self.zero for j in range(d)]

    def dot(self, x, y):
        s = self.zero
        for a, b in zip(x, y, strict=True):
            s = self.add(s, self.mul(a, b))
        return s

    def matvec(self, A, x):
        return [self.dot(row, x) for row in A]

    def axpy(self, a, x, y):
        return [self.add(self.mul(a, b), c) for b, c in zip(x, y, strict=True)]

    def inverse(self, K):
        """Same mixed-column update and final multiplication as Cubic.invert."""
        r = len(K)
        columns = transpose(K)
        M = [[self.dot(x, y) for y in columns] for x in columns]
        X = [self.basis(r, j) for j in range(r)]
        for j in range(r):
            e = self.basis(r, j)
            delta = [self.sub(M[i][j], e[i]) for i in range(r)]
            z = self.matvec(X, delta)
            beta = self.div(self.one, self.add(self.one, z[j]))
            w = [self.mul(beta, x) for x in X[j]]
            X = [[self.sub(X[i][c], self.mul(z[i], w[c])) for c in range(r)]
                 for i in range(r)]
        return [[self.dot(x, y) for y in K] for x in X]


def transpose(A):
    return [list(col) for col in zip(*A, strict=True)]


class Terminal:
    def __init__(self, case, kind=Fraction):
        self.a = Meter(kind)
        self.m, self.d = case["shape"]
        self.coo = [(i, j, kind(Fraction(x))) for i, j, x in case["coo"]]
        assert len(set((i, j) for i, j, _ in self.coo)) == len(self.coo)
        assert all(0 <= i < self.m and 0 <= j < self.d and v for i, j, v in self.coo)
        self.L, self.u = case["L"], kind(Fraction(case["shift"]))
        assert self.u > 0
        self.ell = 10*self.L
        self.normalized = case["mode"] == "normalized"
        self.D = 1
        while self.D < self.m:
            self.D *= (4 if self.normalized else 2)
        # Fixed input tapes permit exact replay and adversarial masks.
        self.depth = case["depth"]
        s = case["sign_bits"]
        w = case["words"]
        assert len(s) == len(w) == self.D
        assert all(len(x) == 2*self.depth for x in w)
        assert not set(s + "".join(w)) - {"0", "1"}
        self.sign = [kind(1) if b == "1" else kind(-1) for b in s]
        self.idx = [i for i, x in enumerate(w) if "1" not in x]
        self.r = case.get("width", len(self.idx))
        self.overflow = len(self.idx) > self.r
        self.scale = kind(Fraction(2**self.depth, isqrt(self.D))) if self.normalized else None
        self.bits = self.D * (1 + 2*self.depth)

    def C(self, x, trans=False):
        a = self.a
        y = [a.zero] * (self.d if trans else self.m)
        for i, j, c in self.coo:
            if trans:
                i, j = j, i
            y[i] = a.add(y[i], a.mul(c, x[j]))
        return y

    def walsh(self, x):
        a = self.a
        y = list(x)
        step = 1
        while step < self.D:
            for i in range(0, self.D, 2*step):
                for j in range(i, i+step):
                    p, q = y[j], y[j+step]
                    y[j], y[j+step] = a.add(p, q), a.sub(p, q)
            step *= 2
        return y

    def omega(self, x, trans=False):
        a = self.a
        if self.overflow:
            return [a.zero] * (self.r if trans else self.m)
        if trans:
            v = x + [a.zero] * (self.D - self.m)
            v = self.walsh([a.mul(c, z) for c, z in zip(self.sign, v, strict=True)])
            if self.normalized:
                v = [a.mul(self.scale, z) for z in v]
            return [v[i] for i in self.idx] + [a.zero]*(self.r-len(self.idx))
        v = [a.zero] * self.D
        for i, j in enumerate(self.idx):
            v[j] = x[i]
        if self.normalized:
            v = [a.mul(self.scale, z) for z in v]
        v = self.walsh(v)
        return [a.mul(c, z) for c, z in zip(self.sign, v, strict=True)][:self.m]

    def T(self, x):
        a = self.a
        scale = a.div(a.one, a.mul(16, self.u))
        return [a.mul(scale, z) for z in self.C(self.C(x, True))]

    def power(self, x, count):
        for _ in range(count):
            x = self.T(x)
        return x

    def F(self, x, trans=False):
        if trans:
            return self.omega(self.power(x, self.ell), True)
        return self.power(self.omega(x), self.ell)

    def moments(self):
        """K from two successive powers. Never build F or a Gram of size m."""
        a = self.a
        even, odd, columns = [], [], []
        for j in range(self.r):
            e = a.basis(self.r, j)
            p = self.power(self.omega(e), 2*self.ell)
            even.append(self.omega(p, True))
            odd.append(self.omega(self.T(p), True))
            b = a.mul(16, self.u)
            columns.append([a.add(a.mul(self.u, a.add(e[i], even[j][i])),
                                  a.mul(b, odd[j][i])) for i in range(self.r)])
        return transpose(even), transpose(odd), transpose(columns)

    def basis_core(self):
        """K by the fused smallCode kernel in PowerApply.lean."""
        a, columns = self.a, []
        for j in range(self.r):
            x = a.basis(self.r, j)
            y = self.F(x)
            t = a.axpy(self.u, y, self.C(self.C(y, True)))
            columns.append(a.axpy(self.u, x, self.F(t, True)))
        return transpose(columns)

    def apply(self, Kinv, b):
        """Evaluate P inverse. The stored inverse has shape r by r."""
        a = self.a
        t = a.matvec(Kinv, self.F(self.C(b), True))
        y = self.C(self.F(t), True)
        scale = a.div(a.one, self.u)
        return [a.mul(scale, a.sub(bi, yi)) for bi, yi in zip(b, y, strict=True)]

    def solve(self, Kinv, b, shifted):
        """Diagnostic PCG on the shifted Gram or physical normal equations."""
        def matrix(p):
            v = self.C(self.C(p), True)
            return self.a.axpy(self.u, p, v) if shifted else v
        return pcg(self.a, matrix, lambda x: self.apply(Kinv, x),
                   b if shifted else self.C(b, True))

    def physical(self, Kinv, source_coo, b):
        """A diagnostic lifted preconditioner for a compressed leading block."""
        n, a = len(b), self.a

        def source(x, trans=False):
            y = [a.zero] * n
            for i, j, c in source_coo:
                if trans:
                    i, j = j, i
                y[i] = a.add(y[i], a.mul(c, x[j]))
            return y

        def precondition(x):
            head = self.apply(Kinv, x[:self.d])
            if self.d == n:
                return head
            scale = a.div(a.one, self.u)
            return head + [a.mul(scale, y) for y in x[self.d:]]

        return pcg(a, lambda p: source(source(p), True), precondition, source(b, True))


def pcg(a, matrix, precondition, rhs):
    n = len(rhs)
    x = [a.zero]*n
    res = list(rhs)
    p = precondition(res)
    rho = a.dot(res, p)
    for i in range(1, n+1):
        v = matrix(p)
        alpha = a.div(rho, a.dot(p, v))
        x = a.axpy(alpha, p, x)
        res = [a.sub(t, a.mul(alpha, y)) for t, y in zip(res, v, strict=True)]
        if not any(res) or i == n:
            return x, i
        s = precondition(res)
        prev, rho = rho, a.dot(res, s)
        p = a.axpy(a.div(rho, prev), p, s)
    raise ValueError("need a nonzero number of columns")
