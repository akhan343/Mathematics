"""Independent rational checks of hypotheses, intermediate identities and costs."""

import argparse
import csv
import json
from fractions import Fraction as Q
from pathlib import Path

from solver import solve

HERE = Path(__file__).parent


def eye(n, scale=Q(1)):
    return [[scale if i == j else Q(0) for j in range(n)] for i in range(n)]


def dot(x, y):
    return sum((a*b for a, b in zip(x, y, strict=True)), Q(0))


def mv(A, x):
    return [dot(row, x) for row in A]


def mm(A, B):
    return [mv(list(zip(*B)), row) for row in A]


def inertia(H, shift):
    """Count positive and negative eigenvalues of H - shift I by congruence."""
    M = [[x - (shift if i == j else 0) for j, x in enumerate(row)]
         for i, row in enumerate(H)]
    pos = neg = 0
    while M:
        r = range(len(M))
        p = next((i for i in r if M[i][i]), None)
        if p is None:
            pair = next(((i, j) for i in r for j in r if M[i][j]), None)
            if pair is None:
                break
            # Replacing e_p by e_p + e_q gives a nonzero diagonal 2*M[p,q].
            p, q = pair
            for i in r:
                M[i][p] += M[i][q]
            for j in r:
                M[p][j] += M[q][j]
        pivot = M[p][p]
        pos += int(pivot > 0)
        neg += int(pivot < 0)
        kept = [i for i in r if i != p]
        M = [[M[i][j] - M[i][p]*M[p][j]/pivot for j in kept] for i in kept]
    return pos, neg


def dense_solve(P, B):
    """Independent elimination for the checker only. P is positive definite."""
    n = len(P)
    aug = [left + list(right) for left, right in zip(P, B)]
    for i in range(n):
        s = aug[i][i]
        assert s > 0
        aug[i] = [a/s for a in aug[i]]
        for j in range(n):
            if i != j:
                h = aug[j][i]
                aug[j] = [x-h*y for x, y in zip(aug[j], aug[i])]
    assert [row[:n] for row in aug] == eye(n)
    return [row[n:] for row in aug]


def inverse_cost(s):
    return 4*s**3 + s*(4*s**2 + 2*s + 2)


def work(n, N, w, r, t):
    return t*(4*N + 4*w + 2*r*r + 14*n + 2) + 2*N + 4*w + 2*r*r + 2*n


class Audit:
    def __init__(self, case):
        self.case = case
        self.n = n = case['n']
        self.N = len(case['entries'])
        self.d, self.k = d, k = case['d'], case['k']
        self.kappa, self.eps = Q(case['kappa']), Q(case['epsilon'])
        assert 1 <= d <= n and 1 <= self.kappa <= k < n and 0 < self.eps < Q(1, 2)
        A = self.A = eye(n, Q(0))
        for i, j, x in case['entries']:
            assert 0 <= i < n and 0 <= j < n and not A[i][j] and Q(x)
            A[i][j] = Q(x)
        At = self.At = list(zip(*A))
        assert max(sum(map(bool, col)) for col in At) <= d
        self.b = list(map(Q, case['b']))
        assert len(self.b) == n and any(self.b)
        H = mm(At, A)
        delta = Q(case['spectral_lower'])
        assert delta > 0 and inertia(H, delta)[1] == 0
        assert inertia(H, self.kappa**2 * delta)[0] <= k
        self.direct = n <= 2*d*k
        self.pivots = []
        self.inv_calls = self.steps = self.active = 0
        self.history = []
        self.previous = [Q(0)]*n
        self.residual = self.b
        self.mixed = None

    def insert(self, M, j, pivot, X):
        assert j == len(self.pivots) and pivot > 0
        self.pivots.append(pivot)
        self.mixed = M
        s = len(M)
        partial = [[M[i][q] if q <= j else Q(i == q) for q in range(s)] for i in range(s)]
        assert mm(partial, X) == eye(s)

    def inverse(self, C, X):
        self.inv_calls += 1
        assert len(self.pivots) == len(C)
        if C:
            assert self.mixed == mm(list(zip(*C)), C)
        assert mm(X, C) == eye(len(C))
        self.V = C
        if self.direct:
            assert C == self.A

    def initialize(self, kept, beta, K):
        assert not self.direct
        norms = [dot(row, row) for row in self.A]
        budget = 2*self.d*self.k
        # Literal keep predicate independent of the solver's sorting procedure.
        chosen = [i for i, v in enumerate(norms) if sum(x >= v for x in norms) <= budget]
        assert kept == chosen == self.case['expected_keep']
        assert beta == self.d * max(x for i, x in enumerate(norms) if i not in chosen)
        assert beta > 0
        self.G = G = [self.A[i] for i in kept]
        C = [[dot(left, right) + (beta if i == j else 0) for j, right in enumerate(G)]
             for i, left in enumerate(G)]
        assert C == self.V and mm(C, K) == eye(len(G))
        n = self.n
        P = eye(n, beta)
        for i in range(n):
            for j in range(n):
                P[i][j] += sum(row[i]*row[j] for row in G)
        self.recovery = dense_solve(P, self.At)
        self.D = mm(self.A, self.recovery)
        assert self.D == [list(row) for row in zip(*self.D)]

    def step(self, i, y, old, z, direction, v):
        assert i == self.steps and old == self.residual
        assert v == mv(self.D, direction)
        assert z == [b-dy for b, dy in zip(self.b, mv(self.D, y))]
        if any(old):
            assert dot(direction, v) > 0
            assert all(dot(prev, v) == 0 for prev in self.history)
            self.history.append(direction)
            assert all(dot(prev, z) == 0 for prev in self.history)
            self.active += 1
        else:
            assert not any(direction) and not any(z) and y == self.previous
        self.previous, self.residual = y, z
        self.steps += 1

    def verify(self, result):
        n, N, k, d = self.n, self.N, self.k, self.d
        m, c, t = result['m'], result['c'], result['t']
        assert (result['n'], result['N']) == (n, N)
        assert 2**(m-1)*self.eps < n <= 2**m*self.eps and c-1 < self.kappa <= c
        j, cap = 6+3*m, 2*d*k
        assert t == 2*d*c*j
        assert self.inv_calls == 1 and self.steps == result['iterations']
        x = list(map(Q, result['x']))
        error = [ax-b for ax, b in zip(mv(self.A, x), self.b)]
        rho2 = dot(error, error)/dot(self.b, self.b)
        assert rho2 <= self.eps**2
        if self.direct:
            assert result['branch'] == 'direct' and self.steps == 0
            assert self.case['expected_keep'] is None
            r, w, pairs = n, None, None
            expected = dict(inverse=inverse_cost(n), dense_mv=2*n**2)
        else:
            assert result['branch'] == 'iterative' and self.steps == t
            assert x == mv(self.recovery, self.previous)
            assert error == [-e for e in self.residual]
            r = len(self.G)
            widths = [sum(g[j] != 0 for g in self.G) for j in range(n)]
            w = sum(widths)
            pairs = sum(width**2 for width in widths)
            assert r <= cap and w <= n*d and pairs <= n*d**2
            recover = work(n, N, w, r, 0)
            expected = dict(norms=2*N, shift=2, gram=2*pairs, diagonal=r,
                            inverse=inverse_cost(r), cg=work(n, N, w, r, t)-recover,
                            recovery=recover)
        assert result['stages'] == expected
        counts = result['counts']
        assert counts['guarded'] == 2*(self.steps-self.active)
        # Separate the four instruction classes, even within a fused update.
        adds, subs = 3*r**3+r, r**3+r**2
        muls, divs = 4*r**3+r**2, r
        if self.direct:
            adds += n*n
            muls += n*n
        else:
            R = N + 2*w + r*r
            adds += N+pairs+r + t*(R+N+5*n) + R
            subs += t*(2*n) + n
            muls += N+pairs+1 + t*(R+N+7*n) + R+n
            divs += 1 + 2*t
        assert (adds, subs, muls, divs) == tuple(counts[k] for k in
                                                 ('adds', 'subs', 'muls', 'divisions'))
        charge = sum(counts[key] for key in ('adds', 'subs', 'muls', 'divisions'))
        assert charge == result['slots'] == sum(expected.values())
        total = 2*N+2 + 2*n*d*d + cap + inverse_cost(cap) + work(n, N, n*d, cap, t)
        uniform = 256*d**3*j*(k**3 + N*c)
        assert charge <= total <= uniform
        # For these small cases even the constant term alone dominates the charge.
        assert charge <= 4608*d**3*(k**3+N*self.kappa)
        return dict(name=result['name'], branch=result['branch'], n=n, N=N, d=d, k=k,
                    kappa=self.kappa, epsilon=self.eps, inverse_order=r, retained_nnz=w,
                    gram_pairs=pairs, scheduled=t, iterations=self.steps,
                    active=self.active, guarded=counts['guarded'], relative_squared=rho2,
                    counted=charge, formula=sum(expected.values()), total_bound=total,
                    uniform_integer_bound=uniform)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    parser = argparse.ArgumentParser()
    parser.add_argument('--input', type=Path, default=HERE/'cases.json')
    parser.add_argument('--results', type=Path, default=HERE/'results.json')
    parser.add_argument('--summary', type=Path)
    args = parser.parse_args()
    cases, saved = json.loads(args.input.read_text()), json.loads(args.results.read_text())
    rows = []
    for case, old in zip(cases, saved, strict=True):
        audit = Audit(case)
        result = solve(case, audit)
        assert result == old
        rows.append(audit.verify(result))
        print(case['name'], result['slots'], 'slots, squared relative residual', rows[-1]['relative_squared'])
    print(len(rows), 'cases passed,', sum(r['guarded'] for r in rows), 'guarded divisions')
    if args.summary:
        with args.summary.open('w', newline='') as f:
            out = csv.DictWriter(f, list(rows[0]), lineterminator='\n')
            out.writeheader()
            out.writerows(rows)


if __name__ == '__main__':
    main()
