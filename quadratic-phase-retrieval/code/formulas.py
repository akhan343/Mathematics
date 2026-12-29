"""Compare the three short formulas in README.md to the stored matrices.

Run from any directory with python3 path/to/code/formulas.py. All variables
are real formal indeterminates. Each residual is converted to a polynomial
over the rationals, so no sampled or floating-point inputs are involved.
"""
import json
from pathlib import Path

from sympy import I, Matrix, Poly, Quaternion, Rational, conjugate, expand, symbols

DATA = Path(__file__).resolve().parents[1] / "certificates"
X = symbols("x0:8", real=True)


def split(*expressions):
    return [v for z in expressions for v in expand(z).as_real_imag()]


def paired(x):
    return [a + I*b for a, b in zip(x[::2], x[1::2])]


def ternary():
    t = X[0]
    a, b, c = paired(X[1:7])
    return X[:7], [t*t, a*conjugate(a), *split(
        2*t*a - 2*conjugate(b)*c,
        2*t*b + a*a + 2*I*conjugate(a)*c,
        2*t*c + 2*a*b, 2*a*c + b*b, c*c)]


def four():
    def pauli(u, v):
        return [u*conjugate(u) - v*conjugate(v), *split(2*u*conjugate(v))]

    a, b, c, d = paired(X)
    return [a, b, c, d], [*pauli(a, b), *pauli(c, d), *split(
        2*(a*conjugate(c) - conjugate(b)*d),
        2*(a*conjugate(d) + conjugate(b)*c))]


def hopf():
    x, y = Quaternion(*X[:4]), Quaternion(*X[4:])
    i, j, k = Quaternion(0,1,0,0), Quaternion(0,0,1,0), Quaternion(0,0,0,1)
    p = Quaternion(*([Rational(1, 2)] * 4))
    result = []
    for z, u in [(x, i), (y, j), (x+y, k), (x+p*y, -i)]:
        w = 2*z.conjugate()*u*z
        if expand(w.a) != 0:
            raise ArithmeticError("non-imaginary quaternion")
        result += [w.b, w.c, w.d]
    return X, result


def compare(formula):
    name = formula.__name__
    signal, expected = formula()
    x = Matrix(signal)
    data = json.loads((DATA / (name+".json")).read_text())["A"]
    if len(data) != len(expected):
        raise ValueError(name)
    for index, (entries, q) in enumerate(zip(data, expected)):
        if name == "four":
            entries = [[a+I*b for a, b in row] for row in entries]
        A = Matrix(entries)
        if A != A.H:
            raise ValueError((name, index, "self-adjointness"))
        residual = Poly(expand((x.H * A * x)[0] - q), *X, domain="QQ")
        if not residual.is_zero:
            raise ArithmeticError((name, index, residual))
    d = 7 if name == "ternary" else 8
    print(f"{name}: {len(data)} self-adjoint matrices, "
          f"{len(data)*d*(d+1)//2} quadratic coefficients agree over QQ")


if __name__ == "__main__":
    for design in (ternary, hopf, four):
        compare(design)
