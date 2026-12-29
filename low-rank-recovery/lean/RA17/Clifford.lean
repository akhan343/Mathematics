module

public import RA17.Clifford.Pattern
public import RA17.Clifford.Transport
public import RA17.Clifford.Minors

/-!
# Hurwitz–Radon constructions and the associated recovery systems

The input parameterization is `d=2^b * 16^a * s`, with `b<4` and `s>0`.
If the extra factor `s` is odd, the number of parameters is the classical
Hurwitz–Radon number. Even extra factors are also allowed.
-/

@[expose] public section
noncomputable section
namespace RA17.Clifford

open Matrix Module

variable {k d r c a b s : ℕ}

/-- One of four explicit designs for the residue modulo four of the exponent of two. -/
def seed (b : ℕ) (hb : b < 4) : Pattern (2^b) (2^b) := by
  match b with
  | 0 => exact Pattern.realPattern
  | 1 => exact Pattern.complexPattern
  | 2 => exact Pattern.quaternionPattern
  | 3 => exact Pattern.octonionPattern
  | _ + 4 => omega

/-- One periodic step tensors with the octonion pencil and doubles. -/
def periodic (A : Pattern k d) : (a : ℕ) → Pattern (k + 8*a) (d * 16^a)
  | 0 => by simpa using A
  | a+1 => by
    rw [Nat.mul_succ, ← Nat.add_assoc, pow_succ, ← Nat.mul_assoc,
      show d * 16^a * 16 = d * 16^a * 8 + d * 16^a * 8 from by omega]
    exact (periodic A a).join Pattern.octonionPattern

/-- Explicit orthogonal designs from an arbitrary factorization. -/
def family (a b s : ℕ) (hb : b < 4) (hs : 0 < s) :
    Pattern (2^b + 8*a) (2^b * 16^a * s) :=
  (periodic (seed b hb) a).inflate s hs

theorem family_gram (a b s : ℕ) (hb : b < 4) (hs : 0 < s) (x : Fin (2^b + 8*a) → ℝ) :
    ((family a b s hb hs).pencil x)ᵀ * (family a b s hb hs).pencil x =
      (∑ i, x i ^ 2) • 1 :=
  (family a b s hb hs).gram x

theorem family_uniform (hb : b < 4) (hs : 0 < s) (hr : 2*r < 2^b * 16^a * s) :
    Uniform r (family a b s hb hs).tests :=
  (family a b s hb hs).tests_uniform hr

theorem family_signed (hb : b < 4) (hs : 0 < s)
    (i : Fin ((2^b * 16^a * s)^2 - (2^b + 8*a))) (u v : Fin (2^b * 16^a * s)) :
    (family a b s hb hs).tests i u v = 0 ∨
    (family a b s hb hs).tests i u v = 1 ∨
    (family a b s hb hs).tests i u v = -1 :=
  (family a b s hb hs).tests_signed _ _ _

theorem hurwitz_radon_le_M (hb : b < 4) (hs : 0 < s) (hc : 1 ≤ c) :
    2^b + 8*a ≤ M (2^b * 16^a * s) c :=
  (family a b s hb hs).le_M (by positivity) hc

theorem mu_le_hurwitz_radon (hb : b < 4) (hr : 2*r < 2^b * 16^a * s) :
    mu (2^b * 16^a * s) r ≤ (2^b * 16^a * s)^2 - (2^b + 8*a) :=
  (family a b s hb (by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hr)).mu_le_sub hr

/-- The neighboring-size bound uses either padding or a principal submatrix. -/
theorem nearby_le_M (hb : b < 4) (hs : 0 < s)
    (h : (2^b * 16^a * s - d) + (d - 2^b * 16^a * s) < c) (hc : c ≤ d) :
    2^b + 8*a ≤ M d c :=
  (hurwitz_radon_le_M (a := a) hb hs (le_refl 1)).trans
    (Transport.nearby hc (by omega))

theorem nearby_improvement (hb : b < 4) (hs : 0 < s)
    (h : (2^b * 16^a * s - d) + (d - 2^b * 16^a * s) < d-2*r)
    (hg : (d-2*r)^2 < 2^b + 8*a) :
    mu d r < d^2 - (d-2*r)^2 := by
  have hk := nearby_le_M hb hs h (Nat.sub_le _ _)
  have hM := M_le_sq d (d-2*r)
  rw [mu_eq_sq_sub_M (by omega : 2*r < d)]
  omega

theorem mu_le_eight (hd : 8 ∣ d) (hr : 2*r < d) : mu d r ≤ d^2-8 := by
  obtain ⟨s,rfl⟩ := hd
  exact (octonionSeed.inflate s).mu_le_sub hr

def nineSeed : Design 9 16 := octonionSeed.join realSeed

theorem mu_le_nine (hd : 16 ∣ d) (hr : 2*r < d) : mu d r ≤ d^2-9 := by
  obtain ⟨s,rfl⟩ := hd
  exact (nineSeed.inflate s).mu_le_sub hr

theorem mu_8_3 : mu 8 3 ≤ 56 := mu_le_eight (by decide) (by decide)
theorem mu_16_7 : mu 16 7 ≤ 247 := mu_le_nine (by decide) (by decide)
theorem mu_24_11 : mu 24 11 ≤ 568 := mu_le_eight (by decide) (by decide)

theorem mu_255_126 : mu 255 126 ≤ 65008 := by
  have h : 17 ≤ M 255 3 :=
    nearby_le_M (a := 2) (b := 0) (s := 1) (by decide) (by decide) (by decide) (by decide)
  rw [mu_eq_sq_sub_M (by decide : 2*126 < 255)]
  exact Nat.sub_le_sub_left h (255^2)

#print axioms nearby_le_M
#print axioms nearby_improvement
#print axioms mu_255_126
#print axioms family_gram
#print axioms family_uniform
#print axioms family_signed
#print axioms hurwitz_radon_le_M
#print axioms mu_le_hurwitz_radon
#print axioms mu_le_eight
#print axioms mu_le_nine
#print axioms mu_8_3
#print axioms mu_16_7
#print axioms mu_24_11

end RA17.Clifford
