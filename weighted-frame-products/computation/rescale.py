#!/usr/bin/env python3
"""Check all eight residual substitutions of degenerate.md exactly, using Python 3.10+.

The coefficient ring is the integers. A sparse dict stores the exponent vector
of each Laurent monomial and its nonzero integer coefficient. No random inputs,
floating-point calculations, or symbolic algebra packages are involved.
"""
from __future__ import annotations


NAMES = "u v w m P a b c d z W f F e eps D".split()
ZERO_POWER = (0,) * len(NAMES)


class Laurent:
    def __init__(self, terms: dict[tuple[int, ...], int]):
        self.terms = {k: v for k, v in terms.items() if v != 0}

    @staticmethod
    def coerce(value: int | Laurent) -> Laurent:
        if isinstance(value, Laurent):
            return value
        if type(value) is not int:
            raise TypeError(value)
        return Laurent({ZERO_POWER: value})

    def __add__(self, other):
        terms = self.terms.copy()
        for k, y in self.coerce(other).terms.items():
            terms[k] = terms.get(k, 0) + y
        return Laurent(terms)

    __radd__ = __add__

    def __mul__(self, other):
        terms = {}
        rhs = self.coerce(other)
        for k, x in self.terms.items():
            for j, y in rhs.terms.items():
                power = tuple(r + s for r, s in zip(k, j, strict=True))
                terms[power] = terms.get(power, 0) + x * y
        return Laurent(terms)

    __rmul__ = __mul__

    def __neg__(self):
        return -1 * self

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __pow__(self, exponent: int):
        if type(exponent) is not int:
            raise TypeError(exponent)
        if exponent < 0:
            if len(self.terms) != 1 or next(iter(self.terms.values())) != 1:
                raise ValueError("Only monomials with coefficient one may be inverted")
            return Laurent({tuple(exponent * r for r in next(iter(self.terms))): 1})
        value = self.coerce(1)
        for _ in range(exponent):
            value *= self
        return value

    def __truediv__(self, other):
        return self * self.coerce(other) ** -1

    def __rtruediv__(self, other):
        return other * self ** -1


def variable(name):
    power = tuple(int(k == name) for k in NAMES)
    if sum(power) != 1:
        raise ValueError(name)
    return Laurent({power: 1})


def main():
    u, v, w, m, P, a, b, c, d, z, W, f, F, e, eps, D = map(variable, NAMES)
    T, n, K = u**2, v**2, w**2
    lam, p = m*P, n*P
    h, delta, L = T*lam, T*m/n, T**-2

    # Equation (6). Lower-case b in the code is b' in the note.
    r, b0, s = u**3*v**3*w*a, u**5*P*w*b/v, T**3*n*K*f
    R, B, S, Z = v*w*c/u, u*v*P*w*d, F/T, n*K*W

    # Equations (4) for both pairs, then (1), in their original order.
    raw = [
        z**2 + h**2*s**2 + delta*(r**2+p**2*b0**2) - 1,
        z*s - D*r*b0 - e*(r**2-p**2*b0**2),
        Z**2 + h**2*S**2 + delta*(R**2+p**2*B**2) - 1,
        Z*S - D*R*B - e*(R**2-p**2*B**2),
        (1-p**2*delta**2)*(L*s**2+S**2) - (L+1),
        L*(z*r-eps*p**3*delta**2*s*b0) + Z*R-eps*p**3*delta**2*S*B,
        L*(z*b0-eps*p*delta**2*s*r) + Z*B-eps*p*delta**2*S*R,
        L*(r*b0-eps*p*delta*z*s) + R*B-eps*p*delta*Z*S,
    ]

    # Equation (7), independently transcribed.
    new = [
        z**2 + T**8*lam**2*n**2*K**2*f**2 + T**4*m*K*(n**2*a**2+T**2*P**4*b**2) - 1,
        z*f - D*T*P*a*b - e*(n**2*a**2-T**2*P**4*b**2),
        n**2*K*W**2 - lam**2*T**6*n**2*K*f**2 + m*(c**2+T**2*P**4*n**2*d**2) - 1,
        W*F - D*T*P*c*d - e*(c**2-T**2*P**4*n**2*d**2),
        (1-T**2*lam**2)*(T**6*n**2*K**2*f**2+F**2) - (1+T**2),
        z*a + K*W*c - eps*P**2*lam**2*(T**6*K*f*b+T**2*F*d),
        z*b + n**2*K*W*d - eps*m**2*(T**4*n**2*K*f*a+F*c),
        T**2*a*b + c*d - eps*m*(T**2*z*f+W*F),
    ]
    factors = [1, T**3*n*K, K, n*K/T, L, v**3*w/u, u*P*w/v, n*P*K]

    # Multiply the third identity by 1-h^2. The extra terms are the
    # fifth residual of (7) and the polynomial version of (5).
    fifth = new[4]
    parameter = (1-K)*(1-T**2*lam**2) - lam**2*(1+T**2)
    for i, (old, scale, rescaled) in enumerate(zip(raw, factors, new, strict=True), 1):
        diff = old - scale*rescaled
        if i == 3:
            diff = (1-h**2)*diff - lam**2*fifth + parameter
        if diff.terms:
            raise ArithmeticError(f"Nonzero residual {i}: {diff.terms}")
        print(f"Residual {i}: exact zero")


if __name__ == "__main__":
    main()
