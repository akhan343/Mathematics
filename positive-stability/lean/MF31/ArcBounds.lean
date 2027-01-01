module

public import MF31.ArcLong

/-! # Scalar envelope for oblique rank-two matrices

The parameter inequalities are the polynomial form of the sector obstruction.
The pointwise estimate has one free coefficient for the vanishing cross moment,
and the remaining correction terms have nonpositive expectation.
-/

@[expose] public section

namespace MF31.Arc
open Real
noncomputable section

private theorem threshold {a D R : ℝ}
    (he : 3*(a-D)^2 ≥ D-a^2) (hl : D ≤ a) (hR : 3*(a-R)^2 ≤ R-a^2) :
    D ≤ R := by
  by_contra! bad
  linarith only [he, hR, bad, mul_nonneg (sub_nonneg.mpr bad.le)
    (show 0 ≤ 2*a-D-R by linarith)]

private theorem smallThreshold {a D : ℝ} (ha : 0 < a) (hu : a ≤ 0.025)
    (hd : a^2 ≤ D) (he : 3*(a-D)^2 ≥ D-a^2) (hl : D ≤ a) :
    D ≤ 2*a*(√a/2)-8*π^2*(√a/2)^3/27 := by
  have hD : 0 ≤ D := (sq_nonneg a).trans hd
  have h4 : D ≤ 4*a^2 := by
    nlinarith only [he, pow_le_pow_left₀ (sub_nonneg.mpr hl)
      (show a-D ≤ a by linarith) 2]
  have ht := sq_sqrt ha.le
  have hs : √a ≤ 0.1582 := by nlinarith [sqrt_nonneg a]
  have hp : π^2 ≤ 9.88 := by nlinarith [pi_lt_d4, pi_pos]
  have hi := mul_le_mul_of_nonneg_right hp (show 0 ≤ √a^3 by positivity)
  have hj := mul_le_mul_of_nonneg_right hs (show 0 ≤ √a^3 by positivity)
  refine h4.trans ?_
  rw [← ht] -- rewrite the powers of a in terms of its square root
  rw [sqrt_sq (sqrt_nonneg _)]
  linarith only [hi, hj, show 0 ≤ √a^3 by positivity]

set_option maxHeartbeats 900000

theorem envelope (a D : ℝ) (ha : 0 < a) (ha' : a ≤ 1/2) (hd : a^2 ≤ D)
    (he : 3*(a-D)^2 ≥ D-a^2) (hl : D ≤ a) :
    ∃ s B L K M N P Q : ℝ, 0 < s ∧ s ≤ 1/2 ∧ D ≤ 2*a*s-B ∧
    L ≤ 0 ∧ M ≤ 0 ∧ N ≤ 0 ∧ P ≤ 0 ∧ 0 ≤ Q ∧
    ∀ x v : ℝ, -1 ≤ x → x ≤ 1 → v ≤ 1 → (x ≤ v ∨ x = 1) →
    (v-x)*max (s - Real.arccos x / (2*Real.pi)) 0 ≤
      B*(v-x) + L*x + K*(v*x) + M*(x^2-1/2) + N*x^3 + P*(x^4-3/4*x^2) + Q*(v-1) := by
  rcases le_total a 0.025 with h | h
  · let s := √a/2
    let B := 8*π^2*s^3/27
    have hs : 0 < s := by unfold s; positivity
    have hu : s ≤ 0.08 := by unfold s; nlinarith [sq_sqrt ha.le, sqrt_nonneg a]
    refine ⟨s,B,0,2*B,0,0,0,0,hs,by linarith,smallThreshold ha h hd he hl,
      le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,?_⟩
    simpa only [zero_mul, add_zero] using (shortSmall hs hu).bound
  rcases le_total a 0.07 with h₁ | h₁
  · refine ⟨0.14,0.0045,0,2*0.0045,0,0,0,0,by norm_num,by norm_num,threshold he hl ?_,
      le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,?_⟩
    · nlinarith only [h,h₁,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₁)]
    · simpa only [zero_mul, add_zero] using short14.bound
  rcases le_total a 0.1 with h₂ | h₂
  · refine ⟨0.19,0.0115,0,2*0.0115,0,0,0,0,by norm_num,by norm_num,threshold he hl ?_,
      le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,?_⟩
    · nlinarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
    · simpa only [zero_mul, add_zero] using short19.bound
  rcases le_total a 0.28 with h₃ | h₃
  · refine ⟨0.32,0.037,-0.034,0.159,-0.069,-0.09,0,0.034,by norm_num,by norm_num,
      threshold he hl ?_,by norm_num,by norm_num,by norm_num,le_rfl,by norm_num,long32⟩
    nlinarith only [h₂,h₃,mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₃)]
  obtain ⟨hsl,hsu⟩ := slope_bounds
  obtain ⟨hcl,hcu⟩ := correction_bounds
  have hh : 0 < 2*π := by positivity
  refine ⟨0.44,0.44-1/3,-0.5*slope/(2*π),(slope+correction/4)/(2*π),-slope/(2*π),
    0,-correction/(2*π),(0.5*slope-correction)/(2*π),by norm_num,by norm_num,
    threshold he hl ?_,div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le,
    div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le,le_rfl,
    div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le,
    div_nonneg (by linarith) hh.le,long44⟩
  nlinarith only [h₃,ha',mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr ha')]

end
end MF31.Arc
