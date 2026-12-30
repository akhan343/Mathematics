"""A fixed, exact, two-edge example checking shifts, congruences and residuals."""
from fractions import Fraction as F
import math

import numpy as np

from check import Counts, chebyshev, inverse, woodbury


def eye(n):
    return F(1)*np.eye(n, dtype=object)


def gram(X, u):
    return X.T @ X + u*eye(X.shape[1])


def positive(X, label):
    """Exact symmetric elimination, requiring strictly positive pivots."""
    assert np.array_equal(X.T, X), label
    for i in range(len(X)):
        p = X[0, 0]
        assert isinstance(p, F) and p > 0, (label, i, float(p))
        X = X[1:, 1:] - (X[1:, :1] @ X[:1, 1:])/p


def relative(X, G, a, b, label):
    positive(X-a*G, label+' lower')
    positive(b*G-X, label+' upper')


def inverse_test(Q, G, eta, label):
    relative(G @ Q @ G, G, 1-eta, 1+eta, label)


def refine(G, Z, lo, hi, label, c):
    # G Z G bounded between multiples of G is the interval test by congruence.
    relative(G @ Z @ G, G, lo, hi, label+' interval')
    Q = chebyshev(G, Z, lo, hi, 2, c)
    # d_2 = 2 w(0)^2 - 1. Pad strictly to allow equality at Chebyshev extrema.
    eta = 1/(2*((hi+lo)/(hi-lo))**2-1)
    inverse_test(Q, G, eta+F(1, 10000), label+' error')
    return Q


def switch(J, Q, u, label, c):
    W = woodbury(J, Q, u, c)
    inverse_test(W, gram(J.T, u), F(1, 4), label)
    return W


def main():
    if not __debug__:
        raise SystemExit('Assertions are required. Run Python without -O.')
    n, k, kappa = 5, 1, 2
    s = F(n*n, 4**4)
    u = [16*kappa*kappa*s*4**i for i in range(3)]
    A = eye(n)
    for i in range(n):
        for j in range(i):
            A[i, j], A[j, i] = F(1, 8), F(-1, 8)
    A[1, 0] = F(1, 16)
    H = A.T @ A
    assert not np.array_equal(H, A @ A.T)
    assert np.count_nonzero(A) == 25 and n/k == 5
    # R=16. This case uses A'=A. The spectrum certificate implies the
    # promised bound for k=1 and kappa=2, and 4sI < H < 16sI.
    relative(H, eye(n), 4*s, 16*s, 'initial spectrum')
    assert u == [F(25, 4), F(25), F(100)]
    B = [A, A[[0, 1, 3, 4]], A[[0, 1, 2]]]
    B[2][0] *= 2
    Pi = [eye(n), eye(n)[[0, 2, 3, 4]], eye(n)[[0, 1, 3]]]
    Pi[1][1] *= 2
    C = [X @ P.T for X, P in zip(B, Pi)]
    Fm = [B[i+1] @ Pi[i].T for i in range(2)]
    K = [gram(C[i], u[i]) for i in range(3)]
    for i in range(3):
        D = np.vstack(B[i:i+2])
        relative(gram(B[i], u[i]), gram(A, u[i]), F(1, 2), F(3, 2), 'row draw')
        relative(gram(Pi[i] @ D.T, u[i]), gram(D.T, u[i]), F(1, 2), F(3, 2), 'col draw')
    c = Counts()
    Q = inverse(K[2], c)
    assert np.array_equal(Q @ K[2], eye(3))
    for i in (1, 0):
        v = u[i+1]
        Z = switch(C[i+1], Q, v, 'dual switch', c)
        U = refine(gram(Fm[i].T, v), Z, F(1, 2), F(3, 2), 'dual', c)
        Z = switch(Fm[i].T, U, v, 'primal switch', c)
        Q = refine(K[i], Z, F(1, 5), F(2, 5), 'primal', c)
    Z = switch(C[0], Q, u[0], 'raw dual switch', c)
    U = refine(gram(B[0].T, u[0]), Z, F(1, 2), F(3, 2), 'raw dual', c)
    Z = switch(B[0].T, U, u[0], 'raw primal switch', c)
    M = refine(gram(A, u[0]), Z, F(1, 2), F(3, 2), 'raw primal', c)
    Q = refine(H, M, F(2, 25), F(11, 50), 'unshifted', c)
    epsilon = F(1, 5)
    inverse_test(Q, H, epsilon, 'final all-RHS energy')
    b = np.array([F(1), F(-2), F(3), F(-4), F(5)], dtype=object)
    x = Q @ (A.T @ b)
    r = A @ x - b
    squared = (r @ r)/(b @ b)
    assert isinstance(squared, F) and squared <= epsilon**2
    print('exact chain passed. switches', c.switches, 'polynomials', c.polynomials,
          'total degree', c.degrees, 'terminal inversions', c.inversions)
    print('all-RHS energy error < 1/5. example relative residual (rounded)',
          f'{math.sqrt(float(squared)):.12g}')


if __name__ == '__main__':
    main()
