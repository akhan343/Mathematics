"""Finite diagnostics for the stacked sparse solver in ../chain.tex.

Dense maps expose every coefficient and suffix. See README.md for the
differences from the theorem. No statistical or complexity claim is made.
"""
import argparse
import csv
import itertools
import json
import math
import sys
import time
from dataclasses import asdict, dataclass
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np
import scipy
from scipy import linalg as la

THETA = 1.e-10
EPS = 1.e-6
BLOCKS = 3
WIDTH = 256
TRIES = 3


class Stop(Exception):
    """A rejected or numerically inconclusive diagnostic path."""


@dataclass
class Counts:
    dots: int = 0
    dot_ops: int = 0
    other_ops: int = 0
    polynomials: int = 0
    degrees: int = 0
    switches: int = 0
    inversions: int = 0
    probes: int = 0
    sign_bits: int = 0
    bernoulli_bits: int = 0
    power_steps: int = 0
    empty_samples: int = 0
    certificates: int = 0

    def dot(self, X, Y):
        r, d = X.shape
        assert d == Y.shape[0]
        self.dots += 1
        self.dot_ops += r * Y.shape[1] * max(2*d-1, 0)
        return X @ Y

    def gram(self, X, shift):
        out = self.dot(X.T, X)
        out[np.diag_indices_from(out)] += shift
        self.other_ops += len(out)
        return out


def chebyshev(G, Z, a, b, m, c):
    """Evaluate r_m(ZG)Z/d_m. Works unchanged with rational object arrays."""
    c.polynomials += 1
    c.degrees += m
    if a == b:
        c.other_ops += Z.size
        return Z / a
    # Arithmetic model charges the scalar constants once.
    delta = b-a
    d0, w, t = 1, (a+b)/delta, 2/delta
    d1 = w
    c.other_ops += 4
    prev = np.zeros_like(Z)
    cur = t * Z
    c.other_ops += Z.size
    for _ in range(1, m):
        # Multiplication order is significant even for symmetric G and Z.
        product = c.dot(Z, c.dot(G, cur))
        nxt = 2*(w*cur - t*product) + (2*t*d1)*Z - prev
        d0, d1 = d1, 2*w*d1 - d0
        prev, cur = cur, nxt
        c.other_ops += 7*Z.size + 5
    c.other_ops += Z.size
    return cur/d1


def woodbury(J, Q, u, c):
    m = len(J)
    c.switches += 1
    c.other_ops += 2*m*m
    return (np.eye(m, dtype=J.dtype) - c.dot(c.dot(J, Q), J.T))/u


def inverse(G, c):
    """No-pivot Gauss-Jordan on an SPD matrix, including the empty case."""
    n = len(G)
    c.inversions += 1
    A = np.hstack((G.copy(), np.eye(n, dtype=G.dtype)))
    for i in range(n):
        if not A[i, i] > 0:
            raise Stop('terminal-pivot')
        A[i] = A[i]/A[i, i]
        idx = np.arange(n) != i
        A[idx] -= A[idx, i, None] * A[i]
        c.other_ops += 2*n + 4*n*(n-1)
    return A[:, n:]


def score_response(X, Q, sqrt_v, signs, c):
    p = X.shape[1]
    J = np.hstack([X.T, sqrt_v*np.eye(p, dtype=X.dtype)])
    c.other_ops += p
    return c.dot(X, c.dot(Q, c.dot(J, signs)))


def rational_checks():
    """Verify a noncommuting residual identity and all sign moments exactly."""
    c = Counts()
    I = np.eye(2, dtype=object)
    Z = np.array([[Fr(1, 2), Fr(1, 8)], [Fr(1, 8), Fr(1, 3)]], dtype=object)
    G = Fr(1)*np.array([[4, 1], [1, 3]], dtype=object)
    a, b = Fr(1, 8), Fr(8)
    assert not np.array_equal(G@Z, Z@G)
    w0 = (a+b)/(b-a)
    W = w0*I - (2/(b-a))*(Z@G)
    T0, T1 = I, W
    d0, d1 = Fr(1), w0
    for m in range(1, 13):
        Q = chebyshev(G, Z, a, b, m, c)
        assert np.array_equal(I - Q@G, T1/d1)
        assert np.array_equal(Q.T, Q)
        T0, T1 = T1, 2*W@T1 - T0
        d0, d1 = d1, 2*w0*d1 - d0
    assert np.array_equal(chebyshev(2*I, I, Fr(2), Fr(2), 1, c), I/Fr(2))
    X = Fr(1)*np.array([[1, 2], [-1, 3], [5, 0]], dtype=object)
    u = Fr(4)
    Q = inverse(X.T@X + u*I, c)
    U = woodbury(X, Q, u, c)
    I3 = np.eye(3, dtype=object)
    assert np.array_equal(U@(X@X.T + u*I3), I3)
    assert np.array_equal(woodbury(X.T, U, u, c), Q)
    signs = np.array(list(itertools.product([-1, 1], repeat=5)), dtype=object).T
    Y = score_response(X, Q, Fr(2), signs, c)
    exact = np.diag(X@Q@X.T)
    assert np.array_equal((Y**2).sum(axis=1)/32, exact)
    assert ((Y**4).sum(axis=1)/32 <= 3*exact**2).all()
    # Enumerate all 8 draws of a weighted row sample.
    p = np.array([Fr(1), Fr(1, 4), Fr(1, 16)], dtype=object)
    E = np.zeros_like(I)
    for bits in itertools.product([0, 1], repeat=3):
        prob = math.prod(pi if bit else 1-pi for bit, pi in zip(bits, p))
        W = np.diag([bit*w for bit, w in zip(bits, [1, 2, 4])])
        E += prob*((W@X).T@(W@X))
    assert np.array_equal(E, X.T@X)
    print('rational checks passed: degrees 1..12, equal endpoints, both switches, '
          '32 sign probes, 8 Bernoulli outcomes')


def gram(X, s):
    return X.T @ X + s*np.eye(X.shape[1])


def op(X):
    return la.norm(X, 2) if X.size else 0.


def span(F, G):
    if not len(G):
        return (1., 1.)
    d = la.eigvalsh(F, G)
    return d[0], d[-1]


def compare(F, G):
    lo, hi = span(F, G)
    return max(hi, 1/lo) if lo > 0 else math.inf


def sym(Q):
    return (Q + Q.T)/2


def energy_error(Q, G):
    if not len(Q):
        return 0.
    L = la.cholesky(G, lower=True)
    return op(L.T @ Q @ L - np.eye(len(Q)))


def mask(A, k):
    n, N = len(A), np.count_nonzero(A)
    R = 1
    while k*R < n and k*R**2 < N:
        R *= 4
    if k*R >= n:
        keep = np.ones_like(A, dtype=bool)
        return R, keep, 0
    heavy = np.count_nonzero(A, axis=0) > R
    Y = A.copy()
    Y[:, heavy] = 0.
    idx = np.argsort(-np.sum(Y*Y, axis=1), kind='stable')[:2*k*R]
    keep = np.broadcast_to(heavy, A.shape).copy()
    keep[idx] = True
    return R, keep, np.sum(heavy)


class Run:
    def __init__(self, name, A, k, h, seed, full, cap, rows, suffixes):
        self.c, self.rng = Counts(), np.random.default_rng(seed)
        self.name, self.n, self.h, self.cap = name, len(A), h, cap
        n = self.n
        self.samples, self.suffixes = rows, suffixes
        self.id = f'{name}-{seed}'
        self.A = A/np.max(abs(A))
        rhs = np.arange(1, n+1, dtype=float)
        original_b = ((-1.)**rhs)*(1 + rhs/n)
        self.b = original_b/np.max(abs(A))
        U, s, V = la.svd(self.A)
        self.a = s[-1]**2
        # Original binary64 inputs and actual outputs for a separate rational audit.
        self.witness = dict(A=[[int(i), int(j), float(A[i, j])] for i, j in zip(*np.nonzero(A))],
                            b=original_b.tolist(), powers=[], lower=float(.999*self.a))
        self.tail = s[k]**2
        self.kappa = 2.**math.ceil(math.log2(s[k]/s[-1]))
        assert self.kappa < n
        self.R, keep, heavy = mask(self.A, k)
        self.rho = [1]
        while self.rho[-1] != self.R:
            i = len(self.rho)
            exponent = i*i if name == 'unequal' else i
            self.rho.append(min(4**exponent, self.R))
        self.masked = np.where(keep, self.A, 0.)
        # Diagnostics only, no singular-vector input to the chain.
        rem = (U[:, k:]*s[k:]) @ V[k:, :]
        em = np.where(keep, rem, 0.)
        mask_err = op(self.A-self.masked)**2/(2*self.R*self.tail)
        mass = np.sum(em**2)/(3*k*self.R*self.tail)
        assert max(mask_err, mass, op(em)/(2*s[k])) <= 1+1.e-8
        j = 0
        if not full:
            while n**2 * 4.**(-j) >= self.a/4:
                j += 1
        self.j0 = j
        self.out = dict(run=self.id, seed=seed, h=h, cap=cap, n=n,
                        ladder='/'.join(map(str, self.rho)),
                        N=np.count_nonzero(self.A), k=k, R=self.R,
                        A_prime_nnz=np.count_nonzero(self.masked), heavy=heavy,
                        mask_error=mask_err, mask_mass=mass, kappa=self.kappa,
                        cond=s[0]/s[-1], j_start=j, j_stop=None, status=None,
                        residual=None, worst_poly=0., worst_reference=0.,
                        worst_switch=0., worst_skew=0., max_degree=0)
        self.stage = 'start'

    def check(self, Q, G, key, tol):
        err = energy_error(Q, G)
        self.out[key] = max(self.out[key], err)
        self.out['worst_skew'] = max(self.out['worst_skew'], op(Q-Q.T)/max(op(Q), 1.e-300))
        if not np.isfinite(err) or err > tol:
            raise Stop(key)
        self.c.other_ops += 2*Q.size
        return sym(Q)

    def refine(self, G, Z, scale=1, final=False):
        if not len(G):
            return Z
        a, b = (0.5/scale, 2.) if final else (0.125/scale, 8.)
        # These intervals are chosen before computing an eigensystem.
        m = math.ceil(math.log(2/THETA)/math.acosh((a+b)/(b-a)))
        self.out['max_degree'] = max(self.out['max_degree'], m)
        Q = chebyshev(G, Z, a, b, m, self.c)
        # Independent reference via congruence with the Cholesky factor of Z.
        L = la.cholesky(Z, lower=True)
        t, V = la.eigh(L.T @ G @ L)
        if t[0] < a or t[-1] > b:
            raise Stop('interval')
        x = (a+b-2*t)/(b-a)
        den = math.cosh(m*math.acosh((a+b)/(b-a)))
        f = (1-np.cos(m*np.arccos(np.clip(x, -1, 1)))/den)/t
        T = L @ V
        reference = (T*f) @ T.T
        rel = op(Q-reference)/op(reference)
        self.out['worst_reference'] = max(self.out['worst_reference'], rel)
        if rel > 1.e-6:
            raise Stop('reference')
        return self.check(Q, G, 'worst_poly', 1.e-6)

    def switch(self, J, Q, u):
        W = woodbury(J, Q, u, self.c)
        return self.check(W, gram(J.T, u), 'worst_switch', .25)

    def signs(self, m, r):
        self.c.sign_bits += m*r
        return 2.*self.rng.integers(0, 2, size=(m, r), dtype=np.int8)-1.

    def sample(self, X, Q, u, v, what):
        # Q is an inverse for X^T X + vI. Its construction precedes every draw.
        c, n, h = self.c, self.n, self.h
        r, d = X.shape
        z = self.signs(r+d, BLOCKS*WIDTH)
        c.probes += z.shape[1]
        Y = score_response(X, Q, math.sqrt(v), z, c)
        e = np.median((Y*Y).reshape(r, BLOCKS, WIDTH).mean(axis=2), axis=1)
        c.other_ops += 2*Y.size
        raw = 2*h*(v/u)*e + n**-10
        c.other_ops += 2*r
        # Bernoulli(4^-j) is the all-zero event of exactly 2j bits.
        exp = np.zeros(r, dtype=int)
        p = np.ones(r)
        while np.any(raw <= p/4):
            take = raw <= p/4
            exp[take] += 1
            p[take] /= 4
        assert np.all(p >= np.minimum(raw, 1.)) and np.all(p >= n**-10)
        assert np.all(p < raw*4.)
        bits = self.rng.integers(0, 2, size=2*sum(exp), dtype=np.int8)
        c.bernoulli_bits += len(bits)
        sums = np.r_[0, np.cumsum(bits)]
        idx = np.r_[0, np.cumsum(2*exp)]
        keep = np.diff(sums[idx]) == 0
        Y = X[keep] * (2.**exp[keep])[:, None]
        c.other_ops += Y.size
        c.empty_samples += int(len(Y) == 0)
        # These eigensolves and exact-score checks do not set probabilities.
        tau = np.zeros(r) if not d else np.sum(X*la.solve(gram(X, v), X.T, assume_a='pos').T, axis=1)
        tau_u = np.zeros(r) if not d else np.sum(X*la.solve(gram(X, u), X.T, assume_a='pos').T, axis=1)
        pos = tau > 0
        ratio = e[pos]/tau[pos] if np.any(pos) else np.ones(1)
        assert np.all(e[~pos] == 0.)
        lo, hi = span(gram(Y, u), gram(X, u))
        self.samples.append(dict(run=self.id, trial=self.j, stage=self.stage, kind=what,
                                 shift=u, next_shift=v, input_rows=r, dim=d, kept=len(Y),
                                 min_p=p.min(), scaled=int(np.sum(keep & (p < 1))),
                                 score_min=ratio.min(), score_max=ratio.max(),
                                 gram_min=lo, gram_max=hi))
        if min(ratio) < .5 or max(ratio) > 2.:
            raise Stop(what+'-estimate')
        if (np.any(p*(1+1.e-6) < np.minimum(1., h*tau_u))
                or np.any(p > (1+1.e-6)*(16*h*(v/u)*tau + 4*n**-10))):
            raise Stop(what+'-probability')
        if lo < .5-1.e-8 or hi > 1.5+1.e-8:
            raise Stop(what+'-sandwich')
        if self.cap is not None and len(Y) > self.cap:
            raise Stop(what+'-cap')
        return Y

    def level(self, u, v, raw, nxt=None):
        c, A = self.c, self.A
        before = asdict(c)
        terminal = nxt is None
        X = self.masked if terminal else A
        if terminal:
            G = c.gram(X, v)
            Z = self.refine(G, raw)
        else:
            Z = raw
        B = self.sample(X, Z, u, v, 'row')
        D = B if terminal else np.vstack([B, nxt[0]])
        Q = self.refine(c.gram(D, v), raw)
        Z = self.switch(D, Q, v)
        Q = self.refine(c.gram(D.T, v), Z)
        sampled = self.sample(D.T, Q, u, v, 'col').T
        C, F = sampled[:len(B)], sampled[len(B):]
        K = c.gram(C, u)
        primal = dual = None
        if terminal:
            QK = inverse(K, c)
        else:
            Bnext, Cnext, Qnext = nxt
            primal = compare(gram(C, v), gram(F, v))
            dual = compare(gram(F.T, v), gram(Cnext.T, v))
            assert max(primal, dual) <= 1.e5
            Z = self.switch(Cnext, Qnext, v)
            Q = self.refine(c.gram(F.T, v), Z)
            Z = self.switch(F.T, Q, v)
            QK = self.refine(K, Z, v/u)
        Z = self.switch(C, QK, u)
        Q = self.refine(c.gram(B.T, u), Z)
        Z = self.switch(B.T, Q, u)
        M = c.gram(A, u)
        R = self.refine(M, Z)
        ek, er = energy_error(QK, K), energy_error(R, M)
        if max(ek, er) > 1.e-6:
            raise Stop('suffix')
        # Shared columns are counted once. Allocate a dense square only at a terminal step.
        W = 1+len(D)+C.shape[1]+np.count_nonzero(sampled)
        if terminal:
            W += C.shape[1]**2
        self.suffixes.append(dict(run=self.id, trial=self.j, stage=self.stage, shift=u,
                                  rows=len(B), cols=C.shape[1], entries_C=np.count_nonzero(C),
                                  entries_F=np.count_nonzero(F), W=W, primal=primal, dual=dual,
                                  dot_ops=c.dot_ops-before['dot_ops'],
                                  other_ops=c.other_ops-before['other_ops'],
                                  degrees=c.degrees-before['degrees'],
                                  switches=c.switches-before['switches'],
                                  error_K=ek, error_M=er))
        return R, (B, C, QK)

    def trial(self):
        j, c, n, A = self.j, self.c, self.n, self.A
        s = n**2 * 4.**(-j)
        lam = 16*self.kappa**2*s
        assert self.a <= 16*s and self.tail <= lam*(1+1.e-8)
        u = self.R * lam
        self.stage = 'mask'
        assert compare(gram(self.masked, u), gram(A, u)) <= 5+1.e-8
        p = 0
        while u < n**2:
            u *= 4
            p += 1
        assert p <= j
        self.stage = 'init'
        raw = self.refine(c.gram(A, 4*u), np.eye(n)/(4*u))
        for i in range(p, -1, -1):
            self.stage = f'terminal_{i}'
            raw, nxt = self.level(u, 4*u, raw)
            u /= 4
        for i in reversed(range(len(self.rho)-1)):
            self.stage = f'edge_{i}'
            u, v = lam*self.rho[i], lam*self.rho[i+1]
            raw, nxt = self.level(u, v, raw, nxt)
        assert u == lam
        self.stage = 'power'
        Q = self.refine(c.gram(A, s), raw, lam/s, final=True)
        P = s*Q
        c.other_ops += Q.size
        L = 10+j+math.ceil(math.log2(n/EPS))
        for _ in range(TRIES):
            y = self.signs(n, 1)
            for _ in range(10*L):
                y = c.dot(P, y)
                scale = np.max(np.abs(y))
                if scale == 0.:
                    break
                y /= scale
                c.other_ops += n
                c.power_steps += 1
            Ay = c.dot(A, y)
            den = c.dot(y.T, y).item()
            num = c.dot(Ay.T, Ay).item()
            c.other_ops += 2
            advance = bool(den > 0 and num <= 4*s*den)
            self.witness['powers'].append(dict(j=j, y=y.ravel().tolist(), advance=advance))
            if advance:
                c.certificates += 1
                return False
        if self.a < s:
            raise Stop('missed-certificate')
        self.stage = 'final'
        Q = self.refine(c.gram(A, 0.), raw, 1+lam/s, final=True)
        rhs = self.b[:, None]
        x = c.dot(Q, c.dot(A.T, rhs))
        self.witness['x'] = x.ravel().tolist()
        r = c.dot(A, x) - rhs
        num, den = c.dot(r.T, r).item(), c.dot(rhs.T, rhs).item()
        c.other_ops += n+2
        self.out['residual'] = math.sqrt(num/den)
        if num > EPS**2*den:
            raise Stop('residual')
        return True

    def run(self):
        try:
            self.j = self.j0
            while not self.trial():
                self.j += 1
            result = 'pass'
        except Stop as exc:
            result = str(exc)
        except la.LinAlgError:
            result = 'factorization'
        self.out.update(j_stop=self.j, stage_stop=self.stage, status=result, **asdict(self.c))
        return self.out


def fixtures():
    n = 40
    d = np.linspace(1., 1.5, n)
    d[0] = 48.
    diag = np.diag(d)
    star = diag.copy()
    star[1:, 0] = 6.*(-1.)**np.arange(1, n)
    v = np.zeros(n)
    v[[0, 5, 12]] = [1., .3, -.25]
    mix = np.diag(np.linspace(1., 1.3, n)) + np.outer(star[:, 0], v)
    rng = np.random.default_rng(312)
    U = la.qr(rng.normal(size=(24, 24)))[0]
    V = la.qr(rng.normal(size=(24, 24)))[0]
    dense = (U*np.r_[15., np.linspace(1.6, 1., 23)]) @ V.T
    clustered = (U*np.r_[1.6, np.linspace(1.6, 1., 23)]) @ V.T
    # (label, matrix, k, h, seed, start trial 0?, optional count cap).
    yield 'diagonal', diag, 1, 4., 101, True, None
    yield 'star', star, 1, 4., 102, True, None
    yield 'row', star.T, 1, 4., 103, True, None
    yield 'mixed', mix, 1, 4., 104, True, None
    yield 'dense', dense, 1, 4., 105, True, None
    yield 'cluster', clustered, 1, 4., 106, True, None
    yield 'twospikes', np.diag(np.r_[32., 16., d[2:]]), 2, 4., 107, True, None
    yield 'tiny-h', mix, 1, .0625, 108, False, None
    yield 'tiny-cap', diag, 1, 4., 109, False, 1
    for scale, seed in ((2.**10, 110), (2.**20, 111), (2.**32, 112)):
        stress = np.diag(np.linspace(1., 1.3, n)) + np.outer(star[:, 0]*scale/48, v)
        yield f'scale2p{int(math.log2(scale))}', stress, 1, 4., seed, scale == 2.**10, None
    # An intentionally selected small-h draw and a nonuniform ladder.
    yield 'col-reject', clustered, 1, .5, 113, False, None
    yield 'unequal', dense, 1, 4., 114, True, None


def write_csv(path, rows):
    with path.open('w', newline='', encoding='utf-8') as f:
        w = csv.DictWriter(f, list(rows[0]), lineterminator='\n')
        w.writeheader()
        for row in rows:
            w.writerow({k: format(v, '.10g') if isinstance(v, (float, np.floating)) else v
                        for k, v in row.items()})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', type=Path, default=Path(__file__).parent/'results')
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Assertions are required. Run Python without -O.')
    print('Python', sys.version.split()[0], 'NumPy', np.__version__, 'SciPy', scipy.__version__)
    start = time.perf_counter()
    rational_checks()
    samples, suffixes, summary, witnesses = [], [], [], {}
    for spec in fixtures():
        case = Run(*spec, samples, suffixes)
        row = case.run()
        witnesses[case.id] = case.witness
        summary.append(row)
        print(row['run'], row['status'], row['stage_stop'], row['residual'])
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out/'witnesses.json').write_text(json.dumps(witnesses, separators=(',', ':'))+'\n')
    for name, rows in [('runs', summary), ('samples', samples), ('suffixes', suffixes)]:
        write_csv(args.out / (name+'.csv'), rows)
    print(len(samples), 'draws,', len(suffixes), 'completed levels,',
          round(time.perf_counter()-start, 3), 'seconds')
    assert any(r['status']=='pass' and r['certificates'] for r in summary)
    assert any(r['status'].endswith('-cap') for r in summary)
    assert any(r['status'].endswith('-sandwich') for r in summary)
    assert any(r['stage']=='edge_2' and r['primal'] is not None for r in suffixes)
    assert any(r['next_shift'] == 16*r['shift'] for r in samples)
    assert any(r['status']=='pass' and r['heavy'] and r['A_prime_nnz'] < r['N'] for r in summary)
    assert all(r['status']=='pass' for r in summary[:7])


if __name__ == '__main__':
    main()
