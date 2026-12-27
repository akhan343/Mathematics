"""Reconstruct the fourth-moment positivity proof using only exact integers and fractions.

Run without arguments for the rank-three bound, use --relaxed for the
cubic with a reduced leading coefficient or --shifted for the sharper rank-three bound, or --quadratic for the
increased quadratic coefficient. Add --write to regenerate the
corresponding Lean input. The Lean development
verifies the polynomial identity and every child box.
"""
import argparse
from fractions import Fraction as Q
from itertools import product
from math import comb, lcm
from pathlib import Path

OUT = Path(__file__).resolve().parents[1] / "lean" / "RA18" / "FourthBernstein.lean"
ZERO = (0, 0, 0, 0)


class Polynomial(dict):
    """Sparse polynomial in four independent real variables."""

    @staticmethod
    def as_poly(other):
        return other if isinstance(other, Polynomial) else Polynomial({ZERO: Q(other)})

    def __add__(self, other):
        result = Polynomial(self)
        for key, value in self.as_poly(other).items():
            result[key] = result.get(key, 0) + value
        return result

    __radd__ = __add__

    def __sub__(self, other):
        return self + self.as_poly(other) * (-1)

    def __rsub__(self, other):
        return self.as_poly(other) - self

    def __mul__(self, other):
        result = Polynomial()
        for key, a in self.items():
            for idx, b in self.as_poly(other).items():
                ij = tuple(t + u for t, u in zip(key, idx))
                result[ij] = result.get(ij, 0) + a * b
        return result

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self * Q(1, other)


def indices(deg):
    return product(*(range(d + 1) for d in deg))


def bernstein(p, deg):
    """Convert x^j by expanding x^j (x + (1-x))^(d-j) along each axis."""
    den = lcm(*(q.denominator for q in p.values()))
    data = dict.fromkeys(indices(deg), 0)
    for exp, val in p.items():
        if not val:
            continue
        if exp not in data:
            raise ValueError("polynomial degree exceeds fixed shape")
        for idx in indices(deg):
            if all(i >= j for i, j in zip(idx, exp)):
                factor = int(val * den)
                for d, i, j in zip(deg, idx, exp):
                    factor *= comb(d - j, i - j)
                data[idx] += factor
    return den, data


def bisect(data, axis, right):
    """Recompute a half-box using exact binomial expansions."""
    n = 6
    child = dict.fromkeys(data, 0)
    for idx, val in data.items():
        j = idx[axis]
        for i in (range(j + 1) if right else range(j, n + 1)):
            key = idx[:axis] + (i,) + idx[axis + 1:]
            c = 2**i * comb(j, i) if right else 2**(n - i) * comb(n - j, i - j)
            child[key] += c * val
    return child


def source(s=Q(7, 8), relaxed=False, quadratic=False, shifted=False):
    """H and H^2 minus the radicand, with four unit-interval parameters."""
    x, p, l, n = [
        Polynomial({tuple(int(i == j) for j in range(4)): Q(1)})
        for i in range(4)
    ]
    L = 3 * l
    m = L * p
    y = m * (1 - x) / 6
    N = L * L + L * (3 - L) * n
    c = Q(9, 8) + 3 * s * x / 8 - 3 * s * y / 2
    W = x + 4 * y
    base = (
        18 - 18 * s * x - 36 * s * y + 9 * s**2 * (x - y) * (x - y)
        - s**3 * (x - y) * (x - y) * (x - y) - 4 * c * c
        - Q(9, 2) * s**2 * y * W
        + Q(2, 3) * m * (c * c - 6 * s * y * c + Q(9, 4) * s**2 * y * W)
    )
    Z = -18 * s**2 * y + Q(2, 3) * m * (-3 * s * c + 9 * s**2 * y)
    q = Q(2, 3) * m - 12 * s * y
    X = 18 * s * y + Q(9, 2) * s**2 * y * x + Q(2, 3) * m * (-2 * c + 6 * s * y)
    Y = -18 * s**2 * y + 2 * s * m
    H = base + q * N + X * L
    if relaxed or quadratic or shifted:
        # Use Y_test - s b b^T for the residual trace inequality.
        if quadratic:
            H += Q(9, 5) * s**2 * (x-y) * (x-y)
        elif relaxed:
            H += Q(3, 4) * s**3 * (x-y) * (x-y) * (x-y)
        H += 8 * s * y * (N - m * L - c * (L - m))
        Y += 12 * s**2 * y
        Z -= 12 * s**2 * y * m
    D = H * H - x * y * (Y * Y * N + 2 * Y * Z * L + Z * Z)
    return H, D


def subdivide(data, depth=0):
    """Choose the first axis minimizing the number of nonpositive children."""
    if min(data.values()) > 0:
        return None
    if depth >= 12:
        raise ValueError("certificate did not close")
    children = [[bisect(data, i, b) for b in (False, True)] for i in range(3)]

    def score(i):
        return sum(v <= 0 for ch in children[i] for v in ch.values())

    best = min(range(3), key=score)
    return (best,) + tuple(subdivide(ch, depth + 1) for ch in children[best])


def grid(name, A):
    def row(i, j):
        return "![" + ", ".join(str(A[i, j, k]) for k in range(7)) + "]"

    def mat(i):
        return "![" + ",\n      ".join(row(i, j) for j in range(7)) + "]"

    return ("private def " + name + " : Grid :=\n  !["
            + ",\n    ".join(mat(i) for i in range(7)) + "]\n\n")


def proof(name, A):
    params = []

    def term(t, expr):
        if t is None:
            label = f"h{len(params)}"
            params.append(f"    ({label} : ∀ i j k, 0 < {expr} i j k)")
            return f"(good_pos _ {label})"
        ax = "XYZ"[t[0]]
        left = term(t[1], f"(l{ax} {expr})")
        right = term(t[2], f"(r{ax} {expr})")
        return f"(good{ax} _ {left} {right})"

    out = term(subdivide(A), "A")
    return (f"private theorem sufficient_{name} (A : Grid)\n"
            + "\n".join(params) + " : Good A :=\n  " + out + "\n\n"), len(params)


HEADER = """module
public import RA18.FourthBernCore
public import RA18.FourthScalars
@[expose] public section
/-! Generated by gtz-selection/experiments/fourth.py.
The kernel checks the root identities and all child coefficients. -/
noncomputable section
namespace RA18.Fourth
open Bern
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000

"""

FOOTER = """
theorem cube_pos (x p l n : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hl : 0 ≤ l) (hl' : l ≤ 1) (hn : 0 ≤ n) (hn' : n ≤ 1) :
    0 < objH x p l n ∧ 0 < objD x p l n := by
  have a := pos_a x p l hx hx' hp hp' hl hl'
  have b := pos_b x p l hx hx' hp hp' hl hl'
  have c := pos_c x p l hx hx' hp hp' hl hl'
  have d := pos_d x p l hx hx' hp hp' hl hl'
  have e := pos_e x p l hx hx' hp hp' hl hl'
  have h : objH x p l n = (1-n)*objH x p l 0 + n*objH x p l 1 := by
    unfold objH height
    ring
  have h' : objD x p l n = (1-n)^2*objD x p l 0 +
      n*(1-n)*(4*objD x p l (1/2)-objD x p l 0-objD x p l 1) + n^2*objD x p l 1 := by
    unfold objD height radicand
    ring
  rcases hn.eq_or_lt with rfl|hpos
  · exact ⟨a,c⟩
  have hnn := sub_nonneg.mpr hn'
  rw [h,h']
  constructor <;> positivity

#print axioms cube_pos
end RA18.Fourth
"""


def generate(relaxed=False, quadratic=False, shifted=False):
    entries = iter([
        ("a", "objH x p l 0"),
        ("b", "objH x p l 1"),
        ("c", "objD x p l 0"),
        ("d", "(4*objD x p l (1/2)-objD x p l 0-objD x p l 1)"),
        ("e", "objD x p l 1"),
    ])
    out = HEADER
    footer = FOOTER
    polynomials = source()
    if relaxed or quadratic or shifted:
        ns = "RA18.Fourth.Quad" if quadratic else "RA18.Fourth.Relax"
        scalars = "QuadraticScalars" if quadratic else "RelaxedScalars"
        if shifted:
            ns, scalars = "RA18.Fourth.Shift", "ShiftScalars"
        out = out.replace("FourthScalars", scalars).replace(
            "namespace RA18.Fourth", "namespace " + ns)
        footer = (footer.replace("end RA18.Fourth", "end " + ns)
                  .replace("objH height", "objH altitude height")
                  .replace("objD height radicand", "objD altitude height rad"))
        if quadratic or shifted:
            out = out.replace("open Bern", "open Bern\nopen Relax (Y1 Z1 rad)")
            polynomials = source(Q(43,49), shifted=True) if shifted else source(Q(18, 19), quadratic=True)
        else:
            polynomials = source(Q(11, 12), relaxed=True)
    for degree, polynomial in enumerate(polynomials, 1):
        den, data = bernstein(polynomial, (6, 6, 6, degree))
        for k in range(degree + 1):
            name, formula = next(entries)
            A = {idx[:3]: v for idx, v in data.items() if idx[3] == k}
            cert, leaves = proof(name, A)
            print(f"{name}: scale {den}, {leaves} boxes, {leaves * len(A)} positive coefficients")
            out += grid(name, A) + cert
            simp = "objH,height,H0,X0,c0" if degree == 1 else "objD,height,radicand,H0,X0,Y0,Z0,c0"
            if relaxed or quadratic or shifted:
                simp = ("objH,altitude,height,H0,X0,c0" if degree == 1 else
                        "objD,altitude,height,rad,H0,X0,Y1,Z1,Y0,Z0,c0")
            out += f"""private lemma good_{name} : Good {name} := by
  apply sufficient_{name}
  {'' if leaves == 1 else 'all_goals '}decide +kernel

private lemma root_{name} (x p l : ℝ) : {den} * {formula} = eval {name} x p l := by
  simp [{simp},eval,B,{name}]
  ring

private lemma pos_{name} (x p l : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hl : 0 ≤ l) (hl' : l ≤ 1) : 0 < {formula} := by
  have h := good_{name} x p l hx hx' hp hp' hl hl'
  rw [← root_{name}] at h
  exact pos_of_mul_pos_right h (by norm_num)

"""
    return out + footer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate Lean source")
    forms = parser.add_mutually_exclusive_group()
    forms.add_argument("--relaxed", action="store_true", help="use the rank-four cubic")
    forms.add_argument("--quadratic", action="store_true", help="increase the quadratic coefficient")
    forms.add_argument("--shifted", action="store_true", help="use the shifted test matrix at 43/49")
    args = parser.parse_args()
    output = OUT.with_name("RelaxedBernstein.lean") if args.relaxed else OUT
    if args.quadratic:
        output = OUT.with_name("QuadraticBernstein.lean")
    if args.shifted:
        output = OUT.with_name("ShiftBernstein.lean")
    text = generate(args.relaxed, args.quadratic, args.shifted)
    if args.write:
        output.write_text(text, encoding="utf-8")
    if output.read_text(encoding="utf-8") != text:
        raise ValueError("Lean source does not match reconstructed certificate")


if __name__ == "__main__":
    main()
