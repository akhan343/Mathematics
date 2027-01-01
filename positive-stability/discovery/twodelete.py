"""Search for an unstable order-three compression of a P² matrix.

Place beside search.py and build minors.so first.  The output feeds the
independent exact test in checks/twodelete.py. Run with plain Python 3.
"""
from time import perf_counter

import numpy as np
from scipy.optimize import minimize

from search import fg


def discover():
    rng = np.random.default_rng(123)
    start = perf_counter()
    n = 5
    for trial in range(100):
        x = np.eye(n) + rng.normal(size=(n, n))*rng.uniform(.15, .75)
        x[:3, :3] = np.eye(3)*.5 + np.roll(np.eye(3), 1, axis=0)*1.3
        x = x.ravel()

        def objective(flat):
            A = flat.reshape(n, n)
            y, d, _ = fg(A, r)
            z, g, _ = fg(A@A, r)
            B = A[:3, :3]
            a = B.trace()
            b = (a*a-np.trace(B@B))/2
            c = np.linalg.det(B)
            v = max(0., a*b-c+r)
            G = d + A.T@g + g@A.T
            G[:3, :3] += v*((b+a*a)*np.eye(3) - a*B.T - c*np.linalg.inv(B).T)
            return y+z+.5*v*v+e*flat@flat, G.ravel()+2*e*flat

        for r, e in [(.05, .0001), (.005, 1e-7), (.0005, 1e-9)]:
            res = minimize(objective, x, jac=True, method='L-BFGS-B',
                           options=dict(maxiter=800, ftol=1e-16, gtol=1e-9))
            x = res.x
            A = x.reshape(n, n)
            q, p = fg(A, .01)[2], fg(A@A, .01)[2]
            v = np.linalg.eigvals(A[:3, :3]).real.min()
            print(trial, r, e, res.nit, q, p, v, perf_counter()-start)
            if q > 1e-7 and p > 1e-7 and v < 0:
                print('Floating candidate', A.tolist())
                for factor in range(1, 2001):
                    M = np.rint(A*factor)
                    if np.min(np.linalg.eigvals(M[:3, :3]).real) >= 0:
                        continue
                    from itertools import combinations
                    if all(np.linalg.det(B[np.ix_(I, I)]) > .1
                           for B in (M, M@M) for k in range(1, 6)
                           for I in combinations(range(5), k)):
                        print('Rounding factor', factor)
                        print('Integer candidate', M.astype(int).tolist())
                        return
    raise RuntimeError('No witness from these starts')


if __name__ == '__main__':
    discover()
