"""Generate integer stationary frames and evaluate the two square equations.

Use python frames.py from any directory. The output fixture is deterministic.
Call system(U, r, X, Y) with SymPy matrices for other data. Setting evaluate=False
returns the affine pencil and right side without expanding large determinants.
"""

import json
import random
from pathlib import Path

import sympy as sp

SEED = 20261219
OUT = Path(__file__).resolve().parents[1] / "certificates" / "frames.json"


def data(n, r):
    """J and the first r coordinate columns."""
    m = n // 2
    assert n == 2 * m and 0 < r <= m
    return (-sp.eye(n)[:, m:]).row_join(sp.eye(n)[:, :m]), sp.eye(n)[:, :r]


def system(U, r, X, Y, evaluate=True):
    """Cramer equations, the product that must be inverted, and the decoded Z."""
    n = U.rows
    J, E = data(n, r)
    K, L = (X + X.T) / 2, (Y + Y.T) / 2
    S, T = X - K, Y - L
    # Column-major stacking. The Lean implementation stacks by rows.
    kron, I, F = sp.kronecker_product, sp.eye(n), sp.eye(r)
    M = (kron(K, I) + kron(S.T, J) + kron(F, E * E.T)).row_join(-kron(F, U))
    M = M.col_join((-kron(F, U.T)).row_join(kron(L, I) + kron(T.T, J)))
    b = E.vec().col_join(sp.zeros(n * r, 1))
    if not evaluate:
        return M, b
    d = M.det(method="domain-ge")
    if d == 0:
        raise ValueError("Singular pencil")
    # Convert Cramer's numerator back to n by r matrices.
    v = d * M.inv(method="DM") * b
    A, B = (v[i : i + n*r, :].reshape(r, n).T for i in (0, n*r))
    left = A.T * A - d**2 * L + A.T * J * A
    right = B.T * B - d**2 * K + B.T * J * B
    guard = d * (E.T * A).det() * (B.T * E).det()
    return left, right, guard, A * B.T / d**2, d


def example(m, r, gen):
    n = 2 * m
    J, E = data(n, r)

    def draws(rows, cols):
        return sp.Matrix(rows, cols, lambda i, j: gen.randint(-2, 2))

    def shear():
        C = draws(m, m)
        return sp.eye(m).col_join(C + C.T)[:, :r]

    def skew():
        C = draws(r, r)
        return C - C.T

    C = sp.Matrix(r, r, lambda i, j: int(i == j) if i >= j else gen.randint(-2, 2))
    A, B, S, T = shear(), shear() * C.T, skew(), skew()
    D = E * C.inv()
    W = J * A * S * D.T + E * (J * B * T).T
    R = draws(n, n)
    if m == 1:
        # Keep a nonzero residual without the repeated singular value of the first draw.
        assert R[1, 1] == -1
        R[1, 1] = 3
    W += (sp.eye(n) - E * A.T) * R * (sp.eye(n) - B * D.T)
    Z = A * B.T
    U = Z + W
    X, Y = B.T * B + S, A.T * A + T
    if m == 1:
        V = U - 4 * (sp.eye(n) - E * A.T)[:, 1:] * (sp.eye(n) - B * D.T)[1:, :]
        N, _ = system(V, r, X, Y, evaluate=False)
        assert (V-Z)*B == J*A*S and (V-Z).T*A == J*B*T and N.det() == 0
        print("Frame exceptional test m=1 r=1 det=0, rank of pencil", N.rank())
    left, right, guard, decoded, det = system(U, r, X, Y)
    assert left.is_zero_matrix and right.is_zero_matrix and guard != 0 and decoded == Z
    matrices = {"U": U, "X": X, "Y": Y, "Z": Z}
    assert all(c.is_Integer for M in matrices.values() for c in M)
    return dict(m=m, r=r, det=int(det), guard=int(guard),
                **{name: [[int(c) for c in row] for row in M.tolist()]
                   for name, M in matrices.items()})


if __name__ == "__main__":
    rng = random.Random(SEED)
    examples = [example(m, r, rng) for m in range(1, 5) for r in range(1, m + 1)]
    OUT.write_text(json.dumps(dict(seed=SEED, cases=examples), indent=2) + "\n")
    for case in examples:
        print("Frame example m=%d r=%d det=%d" % (case["m"], case["r"], case["det"]))
