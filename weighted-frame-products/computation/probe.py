#!/usr/bin/env python3
"""Noncertifying condition diagnostics, symbolic and local-continuation checks."""
import sys

import mpmath as mp
import numpy as np
from scipy.linalg import qr, svdvals

from reference import inputs, decode, check
from discover import unpack


def phases(d):
    x = [decode(r) for r in inputs(d)[0]]
    return np.array([complex(u, v)/den for u, v, den in x])


def numerical(d):
    n, h = d-1, (d-1)//2
    a, b = unpack(np.angle(phases(d)), d)
    s = np.arange(1, d//2+1)[:, None]
    t = np.arange(1, d)[None, :]

    def part(z):
        return 2j*(z[t]*z[(t+s) % d].conj() - z[(t-s) % d]*z[t].conj())

    Jc = np.c_[2*part(a)[:, :h], part(b)]
    J = np.r_[Jc.real, Jc[:h].imag]
    # Fourier correlation with shift j+s.
    R = np.fft.fft(abs(np.fft.fft(a))**2 + abs(np.fft.fft(b))**2)/d
    F = np.r_[R[1:d//2+1].real, R[1:h+1].imag]
    sv = svdvals(J)
    _, pivots = qr(J, mode='r', pivoting=True)
    A = J[:, pivots[:n]]
    sq = svdvals(A)
    inv = np.linalg.inv(A)
    vals = [np.max(abs(F)), sv[-1], sv[-1]**2/d, sv[0]/sv[-1],
            1/sv[-1], sq[-1], sq[0]/sq[-1], np.linalg.norm(inv, np.inf),
            np.linalg.norm(inv@A-np.eye(n), np.inf)]
    rank = (sv > sv[0]*J.shape[1]*np.finfo(float).eps).sum()
    print(d, rank, *[f'{v:.9g}' for v in vals], sep=',', flush=True)


def symbolic(d):
    """Generate the literal Cayley Jacobian and Hessians for a small d."""
    from sympy import I, symbols, expand_complex, conjugate, Matrix, hessian
    h = (d-1)//2
    anchors = [decode(r) for r in inputs(d)[0]]
    t = symbols(f't0:{len(anchors)}', real=True)
    z = [(u+I*v)/w * (1+I*x)/(1-I*x) for x, (u, v, w) in zip(t, anchors)]
    a = [0]+z[:h]+[1]*(1-d % 2)+[conjugate(x) for x in reversed(z[:h])]
    b = [1]+z[h:]
    R = [expand_complex(sum(v[j]*conjugate(v[(j+s) % d])
                            for v in [a, b] for j in range(d)))
         for s in range(1, d//2+1)]
    F = Matrix([x.as_real_imag()[0] for x in R]+[x.as_real_imag()[1] for x in R[:h]])
    return t, F, F.jacobian(t), [hessian(f, t) for f in F]


def continuation(d):
    """MP Newton continuation in the affine slices selected by column pivoting."""
    mp.mp.dps = 75
    h, n = (d-1)//2, d-1
    m = h+n
    z0 = [mp.mpc(u, v)/den for u, v, den in map(decode, inputs(d)[0])]

    def residual_and_J(t):
        z = [c*(1+1j*x)/(1-1j*x) for c, x in zip(z0, t)]
        a = [0]+z[:h]+[1]*(1-d % 2)+[mp.conj(v) for v in reversed(z[:h])]
        b = [1]+z[h:]
        F, J = mp.matrix(n, 1), mp.matrix(n, m)
        for s in range(1, d//2+1):
            r = mp.fsum(v[j]*mp.conj(v[(j+s) % d])
                        for v in [a, b] for j in range(d))
            F[s-1] = mp.re(r)
            if s <= h:
                F[d//2+s-1] = mp.im(r)
            for k in range(m):
                v, j, c = (a, k+1, 4) if k < h else (b, k-h+1, 2)
                u = c*1j*(v[j]*mp.conj(v[(j+s) % d])-v[j-s]*mp.conj(v[j]))
                u /= 1+t[k]**2
                J[s-1, k] = mp.re(u)
                if s <= h:
                    J[d//2+s-1, k] = mp.im(u)
        return F, J

    x = [mp.mpf(0)]*m
    _, J = residual_and_J(x)
    _, p = qr(np.array(J.tolist(), dtype=float), mode="r", pivoting=True)
    p = list(map(int, p))
    for step in range(6):
        x[p[n]] = mp.mpf(step)/200
        for it in range(10):
            F, J = residual_and_J(x)
            if mp.norm(F, mp.inf) < mp.mpf('1e-60'):
                break
            A = mp.matrix([[J[i, j] for j in p[:n]] for i in range(n)])
            delta = mp.lu_solve(A, F)
            for k in range(n):
                x[p[k]] -= delta[k]
        else:
            raise RuntimeError('Newton failed')
        print('Newton', d, 'free index', p[n], 'value', x[p[n]],
              'steps', it, 'max residual', mp.nstr(mp.norm(F, mp.inf), 6))


if __name__ == '__main__':
    if sys.argv[1:] == ['--check']:
        for d in [5, 6]:
            t, F, J, H = symbolic(d)
            point = dict.fromkeys(t, 0)
            rank = J.subs(point).rank()
            upper = max(sum(map(abs, B.subs(point))) for B in H)
            check(rank == d-1 and upper <= 32*d)
            print(f'symbolic d={d} rank={rank} Hessian 1-sum at 0 <= {32*d}')
        continuation(11)
    else:
        print('d,rank,Fmax,sigma_min,sigma_min_squared_per_d,cond,'
              'right_inverse_norm_2,square_min,square_cond,square_inverse_inf,'
              'square_inverse_residual_inf')
        for d in map(int, sys.argv[1:]):
            numerical(d)
