"""Check the exact order-four example and optionally reproduce the template."""
from itertools import combinations
import sys

import sympy as sy


def verify():
    A = sy.Matrix([[4, 3, 6, -5], [-6, 4, 9, -6], [-3, -13, 4, 21], [-5, -21, 6, 34]])
    for B in (A, A*A):
        minors = [B.extract(I, I).det() for k in range(1, 5) for I in combinations(range(4), k)]
        assert min(minors) > 0
        print(minors)
    I = sy.eye(4)
    P = (A + 5*I)**2
    Q = A*A + 25*I
    K = (A - 5*I)*(A + 5*I).inv()
    minor = (I+K*K)[:3, :3].det()
    M = Q[:3, :].col_join(P[3:, :])
    assert M.det() == -2365500 and P.det() == 410062500
    assert minor == sy.Rational(-12616, 273375) == 8*M.det()/P.det()
    print("Mixed determinant", M.det(), "transformed minor", minor)


def template():
    import numpy as np
    from scipy.optimize import minimize

    # Input transcribed from logs/transform.txt
    A = np.array([[.77033163, .40994628, 1.67577837, -.67092563],
                  [-1.52868981, .94626413, 2.73254623, -1.52805151],
                  [-.34649005, -2.21323238, 1.34751858, 3.62075684],
                  [-.94482375, -5.1015804, 2.67433418, 8.35755933]])
    rows = [J for k in range(1, 5) for J in combinations(range(4), k)]
    masks = np.array([[k in J for k in range(4)] for J in rows])
    degrees = np.array([p*len(J) for p in (1, 2) for J in rows]+[8])
    identity = np.eye(4)
    for _ in range(20):
        d = np.linalg.norm(A, axis=0)**.25/np.linalg.norm(A, axis=1)**.25
        A = A*d[:, None]/d
    x = np.r_[A.ravel(), 1.]/abs(A).max()

    def constraints(a):
        B = a[:16].reshape((4, 4))
        t = a[16]
        v = np.concatenate([np.linalg.det(np.where(masks[:, :, None], M, identity))
                            for M in (B, B@B)])
        C = B@B + t*t*identity
        C[3] += 2*t*B[3]
        return np.r_[v, -np.linalg.det(C)] - a[17]**(degrees/2)

    result = minimize(lambda a: -a[17], np.r_[x, .01], method="SLSQP",
                      bounds=[(-1, 1)]*16+[(.05, 2.), (1.e-12, 2)],
                      constraints={"type": "ineq", "fun": constraints},
                      options={"ftol": 1.e-11, "maxiter": 500})
    print("Success", result.success, "margin", result.x[17], "t", result.x[16])
    print(result.x[:16].reshape((4, 4)))


if __name__ == "__main__":
    verify()
    if "--template" in sys.argv:
        template()
