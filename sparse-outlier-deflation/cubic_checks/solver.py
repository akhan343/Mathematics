"""Exact rational execution of the KE01.Cubic.reference field kernels."""

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path

ZERO, ONE = Q(0), Q(1)


@dataclass
class Meter:
    adds: int = 0
    subs: int = 0
    muls: int = 0
    divisions: int = 0
    guarded: int = 0

    @property
    def slots(self):
        return self.adds + self.subs + self.muls + self.divisions

    def add(self, a, b):
        self.adds += 1
        return a + b

    def sub(self, a, b):
        self.subs += 1
        return a - b

    def mul(self, a, b):
        self.muls += 1
        return a*b

    def div(self, a, b, guard=False):
        self.divisions += 1
        if not b:
            if not guard:
                raise ZeroDivisionError('Zero shift or mixed-column pivot')
            self.guarded += 1
            return ZERO
        return a/b

    def dot(self, x, y):
        total = ZERO
        for a, b in zip(x, y, strict=True):
            total = self.add(total, self.mul(a, b))
        return total

    def mv(self, A, x):
        y = []
        for row in A:
            total = ZERO
            for j, a in row.items():
                total = self.add(total, self.mul(a, x[j]))
            y.append(total)
        return y

    def dense(self, M, x):
        return [self.dot(row, x) for row in M]

    def mm(self, M, N):
        cols = list(zip(*N))
        return [[self.dot(row, col) for col in cols] for row in M]


def transpose(rows, n):
    out = [{} for _ in range(n)]
    for i, row in enumerate(rows):
        for j, a in row.items():
            out[j][i] = a
    return out


def invert(C, meter, audit):
    """Invert C via successive column replacements of I by C transpose times C."""
    s = len(C)
    Ct = list(zip(*C))
    M = meter.mm(Ct, C)
    X = [[ONE if i == j else ZERO for j in range(s)] for i in range(s)]
    for j in range(s):
        delta = [meter.sub(M[i][j], ONE if i == j else ZERO) for i in range(s)]
        z = meter.dense(X, delta)
        pivot = meter.add(ONE, z[j])
        inv = meter.div(ONE, pivot)
        row = [meter.mul(inv, a) for a in X[j]]
        X = [[meter.sub(X[i][q], meter.mul(z[i], row[q])) for q in range(s)]
             for i in range(s)]
        if audit:
            audit.insert(M, j, pivot, X)
    Y = meter.mm(X, Ct)
    if audit:
        audit.inverse(C, Y)
    return Y


def select(norms, budget):
    """Include a tied block only if its entire group fits."""
    order = sorted(range(len(norms)), key=norms.__getitem__, reverse=True)
    end = 0
    while end < len(order):
        start = end
        while end < len(order) and norms[order[end]] == norms[order[start]]:
            end += 1
        if end > budget:
            return sorted(order[:start]), norms[order[start]]
    return sorted(order), ZERO


def control(n, d, kappa, eps):
    m, scaled = 0, eps
    while scaled < n:
        scaled *= 2
        m += 1
    c = 0
    while c < kappa:
        c += 1
    return m, c, 2*d*c*(6+3*m)


def rational(a):
    if type(a) not in (str, int):
        raise ValueError('Use integers or quoted rationals for field inputs')
    return Q(a)


def solve(case, audit=None):
    """Solver for promised inputs. Only the checker reads spectral certificates."""
    n, d, k = (case[key] for key in ('n', 'd', 'k'))
    kappa, eps = rational(case['kappa']), rational(case['epsilon'])
    b = list(map(rational, case['b']))
    if not (1 <= d <= n and 1 <= kappa <= k < n and 0 < eps < Q(1, 2)
            and len(b) == n and any(b)):
        raise ValueError('Invalid dimensions, bounds or right-hand side')
    A = [{} for _ in range(n)]
    for i, j, value in case['entries']:
        a = rational(value)
        if not (0 <= i < n and 0 <= j < n and a and j not in A[i]):
            raise ValueError('Each coordinate must occur once with a nonzero value')
        A[i][j] = a
    At = transpose(A, n)
    if any(len(col) > d for col in At):
        raise ValueError('Column degree exceeds d')
    m, c, t = control(n, d, kappa, eps)
    meter = Meter()
    stages = {}
    result = dict(name=case['name'], n=n, N=len(case['entries']), m=m, c=c, t=t)

    def finish(stage):
        stages[stage] = meter.slots - sum(stages.values())

    if n <= 2*d*k:
        dense_A = [[row.get(j, ZERO) for j in range(n)] for row in A]
        K = invert(dense_A, meter, audit)
        finish('inverse')
        x = meter.dense(K, b)
        finish('dense_mv')
        result.update(branch='direct', iterations=0)
    else:
        norms = [meter.dot(row.values(), row.values()) for row in A]
        finish('norms')
        kept, peak = select(norms, 2*d*k)
        beta = meter.mul(Q(d), peak)
        a = meter.div(ONE, beta)
        finish('shift')
        G = [A[i] for i in kept]
        Gt = transpose(G, n)
        r = len(kept)
        C = [[ZERO]*r for _ in range(r)]
        for row in Gt:
            for i, u in row.items():
                for j, v in row.items():
                    C[i][j] = meter.add(C[i][j], meter.mul(u, v))
        finish('gram')
        for j in range(r):
            C[j][j] = meter.add(C[j][j], beta)
        finish('diagonal')
        K = invert(C, meter, audit)
        finish('inverse')

        def recover(p):
            u = meter.mv(At, p)
            v = meter.dense(K, meter.mv(G, u))
            w = meter.mv(Gt, v)
            return [meter.mul(a, meter.sub(u[i], w[i])) for i in range(n)]

        y, residual, direction = [ZERO]*n, b, b
        if audit:
            audit.initialize(kept, beta, K)
        for i in range(t):
            v = meter.mv(A, recover(direction))
            q = meter.dot(residual, residual)
            alpha = meter.div(q, meter.dot(direction, v), guard=True)
            z = [meter.sub(u, meter.mul(alpha, w)) for u, w in zip(residual, v)]
            y = [meter.add(u, meter.mul(alpha, w)) for u, w in zip(y, direction)]
            ratio = meter.div(meter.dot(z, z), q, guard=True)
            if audit:
                audit.step(i, y, residual, z, direction, v)
            direction = [meter.add(u, meter.mul(ratio, w)) for u, w in zip(z, direction)]
            residual = z
        finish('cg')
        x = recover(y)
        finish('recovery')
        result.update(branch='iterative', iterations=t, kept=kept, beta=str(beta))
    result.update(x=list(map(str, x)), stages=stages, counts=vars(meter), slots=meter.slots)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('input', nargs='?', type=Path, default=Path(__file__).with_name('cases.json'))
    cases = json.loads(parser.parse_args().input.read_text())
    print(json.dumps([solve(case) for case in cases], indent=2))
