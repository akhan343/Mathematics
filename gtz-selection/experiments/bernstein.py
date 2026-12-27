"""Reconstruct the six-row positivity proof using only exact integers and fractions.

Run without arguments to check the tracked Lean input. Use --write to regenerate
it. The Lean development verifies the polynomial identity and every child box.
"""
import argparse
from fractions import Fraction as Q
from itertools import product
from math import comb, lcm
from pathlib import Path

OUT = Path(__file__).resolve().parents[1] / "lean" / "RA18" / "Bernstein.lean"
DEG = (5, 4, 3)
ZERO = (0, 0, 0)


class Polynomial(dict):
    """Sparse polynomial in three independent real variables."""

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


def source():
    """RA18.Adapt.poly after a positive affine rescaling of each interval."""
    z = Q("0.2") + Q("0.031") * Polynomial({(1, 0, 0): 1})
    t = Q("0.03") + Q("0.27") * Polynomial({(0, 1, 0): 1})
    l = Q("0.03") + Q("0.27") * Polynomial({(0, 0, 1): 1})
    d = z - Q("0.2")
    a = Q("0.2") + 2 * (Q("0.03") + t)
    b = Q("0.2") + 2 * (Q("0.03") + l)
    A = 2 * z + 3 * (Q("0.03") + t)
    B = 2 * z + 3 * (Q("0.03") + l)
    H = z + 3 * t
    I = z + 3 * l
    Y = Q("0.8") - t - l
    K = 4 * z + 3 * Y
    u = 2 * t * (1 - t)
    v = 2 * l * (1 - l)
    R = b * I + B * 2 * (1 - l)
    return (
        ((1 - d - t) * a * H - A * u) * (b * I - d * (b * I + R) / 2) * K
        - d * R * (H * t + u) * a * K
        - (11 * z - Q("0.8")) * a * b
        * (u * I * K + v * H * K + 2 * Y * (4 - Y) * H * I - Q("2.2") * H * I * K)
    )


def indices():
    return product(*(range(d + 1) for d in DEG))


def bernstein(p):
    """Convert x^j by expanding x^j (x + (1-x))^(d-j) along each axis."""
    den = lcm(*(q.denominator for q in p.values()))
    data = dict.fromkeys(indices(), 0)
    for exp, val in p.items():
        if not val:
            continue
        if exp not in data:
            raise ValueError("polynomial degree exceeds fixed shape")
        for idx in indices():
            if all(i >= j for i, j in zip(idx, exp)):
                factor = int(val * den)
                for d, i, j in zip(DEG, idx, exp):
                    factor *= comb(d - j, i - j)
                data[idx] += factor
    return den, data


def bisect(data, axis, right):
    """Recompute a half-box using exact binomial expansions."""
    n = DEG[axis]
    child = dict.fromkeys(indices(), 0)
    for idx, val in data.items():
        j = idx[axis]
        for i in (range(j + 1) if right else range(j, n + 1)):
            key = idx[:axis] + (i,) + idx[axis + 1:]
            c = 2**i * comb(j, i) if right else 2**(n - i) * comb(n - j, i - j)
            child[key] += c * val
    return child


def proof_tree(data, depth=0):
    """Choose a common subdivision for all six z coefficients."""
    if min(data.values()) > 0:
        return None
    if depth == 10:
        raise ValueError("certificate did not close")
    axis = 1 + depth % 2
    return tuple(proof_tree(bisect(data, axis, right), depth + 1) for right in (False, True))


def certificate(tree):
    """Expand the subdivision into a single generic Lean implication."""
    params = []

    def term(node, expr, depth):
        if node is None:
            name = "h" + str(len(params))
            params.append(f"    ({name} : ∀ i j, 0 < {expr} i j)")
            return f"(good_of_pos _ {name})"
        axis = "X" if depth % 2 == 0 else "Y"
        body = f"(good{axis} _"
        for branch, child in zip(("left", "right"), node):
            body += "\n" + " " * (4 + 2 * depth)
            body += term(child, f"({branch}{axis} {expr})", depth + 1)
        return body + ")"

    body = term(tree, "A", 0)
    statement = "private theorem sufficient (A : Grid)\n"
    statement += "\n".join(params) + " : Good A :=\n"
    return statement + "  " + body + "\n\n", len(params)


def grid(data, i):
    lines = []
    for j in range(5):
        row = ", ".join(str(data[i, j, k]) for k in range(4))
        lines.append("![" + row + "]")
    return "private def C" + str(i) + " : Grid :=\n  ![" + ",\n    ".join(lines) + "]\n"


def generate(den, data, tree):
    text = """module
public import RA18.BernsteinCore
public import RA18.Poly
@[expose] public section
/-! Exact integer coefficients and a subdivision proof.
Regenerate with `python3 gtz-selection/experiments/bernstein.py --write`.
The kernel verifies positivity and the identity with the original polynomial. -/

noncomputable section
namespace RA18.Adapt
open RA18.Bern

"""
    text += "\n".join(grid(data, i) for i in range(6))
    text += """
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private lemma root_identity (x y w : ℝ) :
    @DEN@ * poly (0.2+0.031*x) (0.03+0.27*y) (0.03+0.27*w) =
      B5 x (eval C0 y w) (eval C1 y w) (eval C2 y w)
           (eval C3 y w) (eval C4 y w) (eval C5 y w) := by
  simp [poly,B5,eval,row,B4,B3,C0,C1,C2,C3,C4,C5]
  ring

"""
    text += certificate(tree)[0]
    for i in range(6):
        text += "set_option maxHeartbeats 3000000 in\n"
        text += "set_option maxRecDepth 12000 in\n"
        text += f"private lemma good{i} : Good C{i} := by\n  apply sufficient\n  all_goals decide +kernel\n\n"
    text += """theorem poly_pos (z t l : ℝ) (hz : 0.2 ≤ z) (hu : z ≤ 0.231)
    (ht : 0.03 ≤ t) (hv : t ≤ 0.3) (hl : 0.03 ≤ l) (hk : l ≤ 0.3) : 0 < poly z t l := by
  let x := (z-0.2)/0.031
  let y := (t-0.03)/0.27
  let w := (l-0.03)/0.27
  have hx : 0 ≤ x ∧ x ≤ 1 := by
    unfold x
    have h : (0:ℝ) < 0.031 := by norm_num
    rw [le_div_iff₀ h,div_le_iff₀ h]
    constructor <;> linarith
  have hy : 0 ≤ y ∧ y ≤ 1 := by
    unfold y
    have h : (0:ℝ) < 0.27 := by norm_num
    rw [le_div_iff₀ h,div_le_iff₀ h]
    constructor <;> linarith
  have hw : 0 ≤ w ∧ w ≤ 1 := by
    unfold w
    have h : (0:ℝ) < 0.27 := by norm_num
    rw [le_div_iff₀ h,div_le_iff₀ h]
    constructor <;> linarith
  have h := B5_pos hx.1 hx.2
    (good0 y w hy.1 hy.2 hw.1 hw.2) (good1 y w hy.1 hy.2 hw.1 hw.2)
    (good2 y w hy.1 hy.2 hw.1 hw.2) (good3 y w hy.1 hy.2 hw.1 hw.2)
    (good4 y w hy.1 hy.2 hw.1 hw.2) (good5 y w hy.1 hy.2 hw.1 hw.2)
  rw [←root_identity,show 0.2+0.031*x = z by unfold x; ring,
    show 0.03+0.27*y = t by unfold y; ring,show 0.03+0.27*w = l by unfold w; ring] at h
  exact pos_of_mul_pos_right h (by norm_num)

#print axioms poly_pos
end RA18.Adapt
"""
    return text.replace("@DEN@", str(den))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the Lean coefficient file")
    args = parser.parse_args()
    den, data = bernstein(source())
    tree = proof_tree(data)
    result = generate(den, data, tree)
    if args.write:
        OUT.write_text(result, encoding="utf-8")
    if OUT.read_text(encoding="utf-8") != result:
        raise ValueError("Lean source does not match reconstructed certificate")
    count = certificate(tree)[1]
    print(f"Bernstein certificate verified with scale {den}, {count} boxes, "
          f"{count * len(data)} strict integer coefficient checks")


if __name__ == "__main__":
    main()
