module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! # Small-arc estimates for the rank-two sector theorem

The two fixed arc lengths use polynomial bounds on the sine at the half-angle.
The resulting quintics are verified by shifting near their minima.
-/

@[expose] public section

namespace MF31.Arc
open Real
noncomputable section

/-- The pointwise estimate used for the short arcs. -/
def Short (s B : ℝ) : Prop :=
  3*B ≤ s ∧ ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
  (1-x)*max (s - arccos x / (2*π)) 0 ≤ B*(1+x)

theorem Short.bound {s B : ℝ} (h : Short s B) (x v : ℝ)
    (hx : -1 ≤ x) (hx' : x ≤ 1) (hv : v ≤ 1) (hc : x ≤ v ∨ x = 1) :
    (v-x)*max (s - arccos x / (2*π)) 0 ≤ B*(v-x) + (2*B)*(v*x) := by
  let g := max (s - arccos x / (2*π)) 0
  have hh : (1-x)*g ≤ B*(1+x) := h.2 x hx hx'
  have hb : 0 ≤ B := by
    have h0 := h.2 0 (by norm_num) (by norm_num)
    linarith [le_max_right (s - arccos 0 / (2*π)) 0]
  change (v-x)*g ≤ _
  rcases hc with h₁ | h₁
  · rcases le_total g (B+2*B*x) with h₂ | h₂
    · linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),
        mul_nonneg hb (sq_nonneg x)]
    · linarith only [hh, mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h₂)]
  · have hg : 3*B ≤ g := by
      simp only [g, h₁, arccos_one, zero_div, sub_zero]
      exact h.1.trans (le_max_left _ _)
    rw [h₁]
    linarith only [hb, mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hg)]

set_option maxHeartbeats 900000

theorem shortSmall {s : ℝ} (hs : 0 < s) (hs' : s ≤ 0.08) :
    Short s (8*π^2*s^3/27) := by
  have hp := pi_lt_d4
  have hp2 : π^2 ≤ 10 := by nlinarith [pi_pos]
  have hs2 : s^2 ≤ 0.08^2 := by nlinarith
  constructor
  · have hprod := mul_le_mul hp2 hs2 (sq_nonneg _) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right hprod hs.le, hs]
  intro x hx hx'
  have hB : 0 ≤ 8*π^2*s^3/27 := by positivity
  rcases le_total (s - arccos x / (2*π)) 0 with h | h
  · rw [max_eq_right h, mul_zero]
    exact mul_nonneg hB (by linarith)
  rw [max_eq_left h]
  let t := arccos x
  have ht : 0 ≤ t := arccos_nonneg _
  have ht' : t ≤ s * (2*π) := (div_le_iff₀ (by positivity : 0 < 2*π)).mp
    (sub_nonneg.mp h)
  have hx0 : 0 ≤ x := by
    rw [← cos_arccos hx hx']
    exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos, arccos_nonneg x])
      (by change t ≤ _; nlinarith [pi_pos])
  have hc : 1-x ≤ t^2/2 := by
    have hc := one_sub_sq_div_two_le_cos (x := arccos x)
    rw [cos_arccos hx hx'] at hc
    unfold t
    linarith
  refine (mul_le_mul_of_nonneg_right hc h).trans ?_
  refine le_trans (b := 8*π^2*s^3/27) ?_ (by nlinarith only [mul_nonneg hB hx0])
  change t^2/2*(s-t/(2*π)) ≤ _
  field_simp
  linarith only [mul_nonneg (sq_nonneg (3*t-4*π*s)) (show 0 ≤ 3*t+2*π*s by positivity)]

private theorem sinSquare {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 0.6) :
    sin y ^ 2 ≤ y^2-0.31*y^4 := by
  have ht : y^2 ≤ 0.36 := by nlinarith
  have hp := (abs_le.mp (sin_bound (x := y) (by rw [abs_of_nonneg hy]; linarith))).2
  rw [abs_of_nonneg hy] at hp
  have hb : sin y ≤ y - 0.16*y^3 := by
    linarith only [hp, mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ y^3),
      show 0 ≤ y^3 by positivity]
  have hl := sin_nonneg_of_nonneg_of_le_pi hy (by linarith [pi_gt_three])
  have hr := pow_le_pow_left₀ hl hb 2
  linarith only [hr, mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ y^4),
    show 0 ≤ y^4 by positivity]

private theorem quintic14 (y : ℝ) (hy : 0 ≤ y) (hu : y ≤ 0.6) :
    (0.14+0.0045-0.318*y)*(y^2-0.31*y^4) ≤ 0.0045 := by
  let z := y - 0.3
  have hl : -0.3 ≤ z := by unfold z; linarith
  have hr : z ≤ 0.3 := by unfold z; linarith
  have hz : z^2 ≤ 0.09 := by nlinarith
  have hz' : z^3 ≤ 0.027 := by
    linarith only [mul_le_mul hr hz (sq_nonneg _) (by norm_num)]
  have h : 0 ≤ -0.09858*z^3 - 0.103075*z^2 + 0.283032*z + 0.1392727 := by
    linarith
  have hp := mul_nonneg (sq_nonneg z) h
  unfold z at hp
  linarith only [hp, hy]

private theorem quintic19 (y : ℝ) (hy : 0 ≤ y) (hu : y ≤ 0.6) :
    (0.19+0.0115-0.318*y)*(y^2-0.31*y^4) ≤ 0.0115 := by
  let z := y - 0.414
  have hl : -0.42 ≤ z := by unfold z; linarith
  have hr : z ≤ 0.42 := by unfold z; linarith
  have hz : z^2 ≤ 0.18 := by nlinarith
  have hz' : z^3 ≤ 0.076 := by
    linarith only [mul_le_mul hr hz (sq_nonneg _) (by norm_num)]
  have h : 0 ≤ -0.09858*z^3 - 0.1415956*z^2 + 0.2524798632*z + 0.1877431656448 := by
    linarith
  have hp := mul_nonneg (sq_nonneg z) h
  unfold z at hp
  linarith only [hp, hu]

private theorem shortFixed {s B : ℝ} (hb : 0 ≤ B) (hs : s ≤ 0.19) (hc : 3*B ≤ s)
    (hq : ∀ y : ℝ, 0 ≤ y → y ≤ 0.6 → (s+B-0.318*y)*(y^2-0.31*y^4) ≤ B) :
    Short s B := by
  refine ⟨hc, ?_⟩
  intro x hx hx'
  rcases le_total (s - arccos x / (2*π)) 0 with h | h
  · rw [max_eq_right h, mul_zero]
    exact mul_nonneg hb (by linarith)
  rw [max_eq_left h]
  let y := arccos x / 2
  have hy : 0 ≤ y := div_nonneg (arccos_nonneg _) (by norm_num)
  have he : arccos x / (2*π) = y/π := by unfold y; ring
  rw [he] at h ⊢
  have hu : y ≤ 0.6 := by
    have ht := (div_le_iff₀ pi_pos).mp (sub_nonneg.mp h)
    nlinarith [pi_lt_d4, pi_pos]
  have ht : 0.318*y ≤ y/π := (le_div_iff₀ pi_pos).mpr (by nlinarith [pi_lt_d4])
  have hl := mul_le_mul (show s+B-y/π ≤ s+B-0.318*y by linarith) (sinSquare hy hu)
    (sq_nonneg _) (by linarith)
  have hm := hl.trans (hq y hy hu)
  have hx2 : x = 1-2*sin y ^ 2 := by
    have h2 : 2*y = arccos x := by unfold y; ring
    rw [sin_sq_eq_half_sub, h2, cos_arccos hx hx']
    ring
  rw [hx2]
  linarith only [hm]

theorem short14 : Short 0.14 0.0045 :=
  shortFixed (by norm_num) (by norm_num) (by norm_num) quintic14

theorem short19 : Short 0.19 0.0115 :=
  shortFixed (by norm_num) (by norm_num) (by norm_num) quintic19

end
end MF31.Arc
