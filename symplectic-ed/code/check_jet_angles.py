"""Replay the two residue charts for SP-03, Section 24.

Uses ordinary integer matrices in object arrays. Reduction modulo 17^2
implements differentiation by finite differences with step 17. This
calculation is independent of the kernel proofs. It tests the scalar
obstructions, not completeness of an ED fiber.
"""

import platform
import resource
import sys
from time import perf_counter

import numpy as np

P = 17
N = P**2
HALF = pow(2, -1, N)
I = np.eye(2, dtype=object)
K = np.array([[0, -1], [1, 0]], dtype=object)
Z = 0 * I
ZERO = np.zeros((8, 8), dtype=object)
SAMPLE_A = (15, 2, 9, 15, 7, 14, 10, 16)
SAMPLE_B = (7, 2, 3, 1, 4, 12, 14, 15)


def check(condition):
    if not condition:
        raise ArithmeticError("failed residue condition")


def inverse(x):
    return pow(int(x), -1, N)


def adj(a):
    return a.trace() * I - a


def inv(a):
    det = a[0, 0]*a[1, 1] - a[0, 1]*a[1, 0]
    return adj(a) * inverse(det) % N


def block(a, i, j):
    return a[2*i:2*i+2, 2*j:2*j+2]


def gap(a):
    return a[0, 1] - a[1, 0]


def delta(d):
    check((d % P == 0).all())
    return d // P % P


def frame(sample, i, u):
    a, b = np.array(sample, dtype=object).reshape(2, 4)
    x, y, z = 1-u*u, i*(1+u*u), 2*u
    j = inverse(x)
    n = np.array([[1, 0], [0, -x], [-z*j, -y], [y*j, -z]], dtype=object)
    v = HALF*np.array([[1, 0], [0, -j], [z*j, y*j*j], [-y*j, z*j*j]], dtype=object)
    f, t, h, r, l, w = [
        left.T @ np.diag(diag) @ right % N
        for left, right in ((n, n), (n, v), (v, v))
        for diag in (a*b, a*a+b*b)
    ]
    s = inv(f)
    return np.block([
        [Z, -i*HALF*(r.T - h.T@s@t), -l + h.T@s@h, -i*HALF*(w - h.T@s@r)],
        [-2*I, i*s@t, 2*s@h, i*s@r],
        [Z, -HALF*f, Z, -HALF*h], [Z, Z, Z, I]
    ]) % N


def generator(a, b, c, d):
    return np.block([[a, b, Z, Z], [c, d, Z, Z],
                     [Z, Z, -d.T, -b.T], [Z, Z, -c.T, -a.T]]) % N


def right(f, u):
    return np.block([[Z, -f, Z, Z], [f, Z, Z, Z],
                     [u, Z, Z, f.T], [Z, -u, -f.T, Z]]) % N


class Frame:
    def __init__(self, d):
        self.d = d
        self.m = block(d, 1, 1)
        self.b = block(d, 2, 1)
        self.c = block(d, 1, 2)
        self.q = inv(self.b)
        self.w = block(d, 1, 3)
        self.h = block(d, 2, 3)
        self.u, self.u2, self.u3 = [-K@block(d, 0, j) for j in (1, 2, 3)]
        self.mi = inv(self.m)
        self.a = generator((K@self.q@self.h).T, HALF*block(d, 0, 2)@K,
                           (-K@self.q).T, HALF*self.c@K)
        self.r = right(Z, K)
        self.t = (-self.a@d - d@self.r) % N

    def tau(self, y):
        return int((block(y, 3, 2) + self.q@(block(y, 2, 0)
                    - self.h@block(y, 3, 0))).trace()) % P

    def cancel(self, y):
        f = -self.q@block(y, 2, 0)
        c = block(y, 3, 1)@self.q
        a = generator((block(y, 3, 3)-c@self.h).T,
                      HALF*(block(y, 0, 0) + block(self.d, 0, 1)@f), c.T,
                      HALF*(block(y, 1, 0) + self.m@f))
        r = right(f, Z)
        v = ZERO.copy()
        v[6:, :2] = (-block(y, 3, 2) + f.T)@K
        anchor = ZERO.copy()
        anchor[:2, 4:6] = -K
        free = (-y - a@self.d - self.d@r - v@anchor) % N
        return a, r, free, v, v@anchor % N

    def coeffs(self):
        # Solve the skew constraints by the adjugate of m.
        j = inverse(self.m.trace())
        alpha = -gap(self.b@adj(self.m))*j
        beta = -gap(adj(self.m)@self.c)*j
        s = (alpha*K - self.b)@self.mi % N
        z = self.mi@(beta*K-self.c) % N
        check(((s-s.T) % N == 0).all() and ((z-z.T) % N == 0).all())
        o = -HALF*(block(self.d, 2, 2)+(self.m-z@(alpha*K)).T+s@self.c)
        l = self.h + I - s@z + s@(self.w-z)
        q = self.w - z - z@l
        u, c, g = self.u, self.u2, self.u3
        linear = np.block([
            [Z, Z, Z, Z], [-z@u.T-c.T, Z, Z, Z],
            [(s@z-I)@u.T+s@c.T, -o@u, -o@c, -o@g],
            [Z, K@(I-o.T@self.m+l.T), K@(q.T-o.T@self.c), K@o.T@(z-z@l-q)]
        ])
        square = ZERO.copy()
        square[6:, :2] = K@(o.T@(z@u.T+c.T)+g.T)
        return linear % N, square % N

    def stationary(self, marked):
        l, sq = self.coeffs()
        check(self.tau(l) == 0)
        skew = gap(block(sq, 3, 0) - block(l, 3, 1)@self.q@block(l, 2, 0)) % P
        a0, b0, t0, c, _ = self.cancel(l)

        def motion(theta):
            a = a0+theta*self.a
            b = b0+theta*self.r
            t = t0+theta*self.t
            ld, qd = Frame((self.d + P*t) % N).coeffs()
            e = delta(ld-l)+sq-HALF*(c@self.d+a@a@self.d+self.d@b@b)-a@self.d@b
            third = (delta(qd-sq) + a@e + e@b
                     + HALF**2*(a@a@a@self.d+self.d@b@b@b)
                     + HALF*(a@a@self.d@b+a@self.d@b@b))
            return self.tau(e), gap(block(third, 3, 0)) % P

        base = motion(0)[0]
        slope = (motion(1)[0]-base) % P
        check(slope != 0 and (skew == 0) == marked)
        if marked:
            theta = -base*inverse(slope) % P
            tau, cubic = motion(theta)
            check(tau == 0 and cubic != 0)
            return slope, theta, cubic
        return skew, slope

    def tilt(self, s, z, a, t):
        u, c, g = self.u, self.u2, self.u3
        o = -HALF*(block(self.d, 2, 2)+(self.m-z@a).T+s@self.c)
        l = t*(self.h+I+s@self.w) - 2*s@z
        q = t*self.w - 2*z - z@(self.h+s@self.w)
        return np.block([
            [Z, Z, Z, Z], [-z@u.T-t*c.T, Z, Z, Z],
            [(s@z-t*I)@u.T+t*s@c.T, -t*o@u, -t*o@c, -t*o@g],
            [Z, K@(t*(I-o.T@self.m)+l.T), K@(q.T-t*o.T@self.c), Z]
        ]) % N

    def trace_test(self):
        check(self.m.trace() % P == 0)
        d, a, b, t = self.d, self.a, self.r, self.t
        m1, b1, c1 = (block(t, i, j) for i, j in ((1, 1), (2, 1), (1, 2)))
        check(gap(self.b@adj(self.m)) % P == 0)
        check(gap(self.b@adj(m1)+b1@adj(self.m)) % P == 0)
        tr = m1.trace() % P
        beta = -gap(adj(self.m)@self.c)*inverse(tr) % P
        s, z = -self.b@self.mi % N, self.mi@(beta*K) % N
        l = self.tilt(s, z, Z, 0)
        check(self.tau(l) == 0)

        def derivative(v):
            m2, b2 = block(v, 1, 1), block(v, 2, 1)
            alpha = -gap(self.b@adj(m2)+b2@adj(self.m)+b1@adj(m1))*inverse(tr)
            beta1 = (-gap(adj(m1)@self.c+adj(self.m)@c1)-beta*m2.trace())*inverse(tr)
            s1 = (alpha*K - b1 - s@m1)@self.mi
            z1 = self.mi@(beta1*K - self.c - m1@z)
            moved = Frame((d + P*t) % N).tilt(s+P*s1, z+P*z1, alpha*K, P)
            return delta(moved-l)

        e = HALF*(a@t + t@b)
        ae, be, ve, _, ce = self.cancel(e)
        al, bl, vl, _, cl = self.cancel(l)
        lift = vl+l+cl
        drift = HALF*(a@lift+lift@b+al@t+t@bl)
        h = derivative(ve)
        n = derivative(vl)-derivative(ZERO)
        linear = self.tau(drift+h)
        quad = self.tau(n)
        rate = -linear*inverse(quad) % P
        a2, b2 = ae+rate*al, be+rate*bl
        q, r = ve+ce+rate*lift, rate*(h+rate*n)
        extra = (HALF*(a@r+r@b+a2@q+q@b2)
                 + HALF**2*(a@t@b2+a2@t@b+a@q@b))
        radial = gap(block(extra, 3, 0)) % P
        check(linear != 0 and quad != 0 and radial != 0)
        return tr, linear, quad, radial


def main():
    started = perf_counter()
    print("Python", platform.python_version(), "NumPy", np.__version__)
    print("p = 17, exact residues modulo 289, deterministic")
    print("A", SAMPLE_A, "B", SAMPLE_B)
    for root in (4, 13):
        i = root-(root**2+1)*inverse(2*root) % N
        check((i*i+1) % N == 0)
        print("image of i", root)
        control = Frame(frame(SAMPLE_A, i, 2))
        check(control.tau(control.coeffs()[0]) == 2)
        check(Frame(frame(SAMPLE_B, i, 2)).m.trace() % P != 0)
        print("mark (slope, angle, cubic)", Frame(frame(SAMPLE_A, i, 0)).stationary(True))
        for u in (3, 5, 6, 7, 10, 11, 12, 14):
            print("ordinary", u, "(skew, slope)", Frame(frame(SAMPLE_A, i, u)).stationary(False))
        for u in (3, 6, 11, 14):
            print("trace", u, "(derivative, linear, quadratic, radial)",
                  Frame(frame(SAMPLE_B, i, u)).trace_test())
    print("All residue conditions passed. No numerical roots counted.")
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print("seconds", round(perf_counter()-started, 4), "peak RSS bytes",
          peak if sys.platform == "darwin" else peak*1024)


if __name__ == "__main__":
    main()
