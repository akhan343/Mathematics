"""Replay frame certificates from integers, independently of the generator.

No numerical solver, floating point arithmetic, or modular rank heuristics.
Columns of both Jacobians are constructed by applying the corresponding
linear map to basis elements. Rows use ordinary row-major ordering.
"""

import json
from pathlib import Path

from flint import fmpz_mat

FIXTURE = Path(__file__).resolve().parents[1] / "certificates" / "frames.json"


def matrix(n, m, f):
    return fmpz_mat(n, m, [int(f(i, j)) for i in range(n) for j in range(m)])


def tr(X):
    return X.transpose()


def split(X):
    def part(sign):
        Z = X + sign * tr(X)
        assert all(c % 2 == 0 for c in Z.entries())
        return matrix(X.nrows(), X.ncols(), lambda i, j: Z[i, j] // 2)

    return part(1), part(-1)


def verify(case):
    m, r = case["m"], case["r"]
    n = 2*m
    assert 1 <= r <= m
    J = matrix(n, n, lambda i, j: int(j == m+i) - int(i == m+j))
    E = matrix(n, r, lambda i, j: i == j)
    P = E * tr(E)
    U, X, Y, Z = (fmpz_mat(case[k]) for k in ("U", "X", "Y", "Z"))
    K, S = split(X)
    L, T = split(Y)
    C = tr(E) * Z * E
    assert C.det() == 1 and Z.rank() == r
    B = tr(Z) * E
    D = C.inv()
    A = Z * E * matrix(r, r, lambda i, j: D[i, j])
    assert tr(E) * A == tr(E) * E and Z == A * tr(B)
    assert tr(B)*B == K and tr(A)*A == L
    assert (tr(A)*J*A).is_zero() and (tr(B)*J*B).is_zero()
    W = U-Z
    assert W*B == J*A*S and tr(W)*A == J*B*T
    for V, R in ((Z, W), (tr(Z), tr(W))):
        assert (tr(V)*J*V).is_zero()
        Q = tr(R)*V*J
        assert tr(Q) == -Q
    assert A*K + J*A*S + P*A - U*B == E
    assert (B*L + J*B*T - tr(U)*A).is_zero()

    # Jacobian before the frames are eliminated. The first block row is
    # the inhomogeneous linear solve. The second is the two square errors.
    rows = 2*n*r
    parameters = 2*r*r
    columns = []
    for j in range(rows + parameters):
        a = matrix(n, r, lambda i, l: i*r + l == j)
        b = matrix(n, r, lambda i, l: n*r + i*r + l == j)
        # Vary X and Y along twice each standard basis vector.
        k, s = split(matrix(r, r, lambda i, l: 2 * (rows+i*r+l == j)))
        l, t = split(matrix(r, r, lambda i, l: 2 * (rows+r*r+i*r+l == j)))
        da = a*K + A*k + J*(a*S + A*s) + P*a - U*b
        db = b*L + B*l + J*(b*T + B*t) - tr(U)*a
        ea = tr(a)*A + tr(A)*a - l + tr(a)*J*A + tr(A)*J*a
        eb = tr(b)*B + tr(B)*b - k + tr(b)*J*B + tr(B)*J*b
        columns.append(da.entries()+db.entries()+ea.entries()+eb.entries())
    det = fmpz_mat([col[:rows] for col in columns[:rows]]).det()
    assert det == case["det"] and det != 0
    assert case["guard"] == det**(2*r+1) * C.det()
    # The Schur complement is the derivative with respect to X,Y.
    # Its determinant in standard coordinates is full/(det*2**parameters).
    full = fmpz_mat(columns).det()
    assert full != 0
    print(f"Frame check m={m} r={r} unknowns={parameters} detFull={full}")


if __name__ == "__main__":
    cases = json.loads(FIXTURE.read_text())["cases"]
    assert [(x["m"], x["r"]) for x in cases] == [
        (m, r) for m in range(1, 5) for r in range(1, m+1)]
    for case in cases:
        verify(case)
    print("Frame checks passed for 10 points on 10 separate fibres. No completeness test.")

