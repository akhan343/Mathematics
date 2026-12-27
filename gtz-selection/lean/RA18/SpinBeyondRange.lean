module
public import RA18.SpinSharp
@[expose] public section
/-! Quantitative stability near the zero of the determinant moment. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin.Sharp
set_option maxHeartbeats 1800000
variable {ι : Type} [Fintype ι]

private lemma xx_scale (C : Mat) (t : ℝ) : xx (t • C) = t^2 * xx C := by
  simp only [xx,mean,trace_smul,smul_eq_mul]
  ring


theorem stability (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hs : ∑ i, d i = 1) (hb : Balanced A d) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 61/67)
    (ho : objective (T A d) (R A d) s ≤ 0) :
    1 - xx (R A d) ≤ 1/7000 ∧ var (T A d) ≤ 1/800 := by
  let t := Real.sqrt (s / (61/67))
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht : t^2 = s / (61/67) := Real.sq_sqrt (by positivity)
  have h₂ := hs1
  have ht1 : t ≤ 1 := by nlinarith only [ht,h₂]
  have h := rational (T A d) (t • R A d) (T_normal A d hb)
    (R_symm A d t) (scaled_bounds A d hd hs hb t ht0 ht1)
  rw [objective_scale,ht,show (61/67:ℝ) * (s / (61/67)) = s by ring] at h
  rcases h with h|⟨hx,hv⟩
  · exact False.elim (ho.not_gt h)
  rw [xx_scale,ht] at hx
  have hr := bounds A d hd hs hb
  have hxx : 99/100 ≤ xx (R A d) := hx.trans
    (mul_le_of_le_one_left hr.xlo (by linarith only [h₂]))
  have h₁ : 9/10 ≤ s := by
    linarith only [hx,mul_le_of_le_one_right (show 0 ≤ s/(61/67) by positivity) hr.xhi]
  have hc : (R A d).IsSymm := by simpa using R_symm A d 1
  have h₃ := (near_tight _ _ (T_normal A d hb) hc hr _ h₁
    (by linarith only [h₂]) hxx hv).trans ho
  have h₄ : -(12:ℝ)/100000 ≤ Icosa.f s := by
    have hc : -(12:ℝ)/100000 ≤ Icosa.f (61/67) := by norm_num [Icosa.f]
    rcases hs1.eq_or_lt with h|h
    · rwa [h]
    exact hc.trans (anti hs0 (by norm_num) h).le
  have h₅ : 0 ≤ 1/10 - 10*s*(1-xx (R A d)) := by
    linarith only [mul_le_mul h₂ (show 1-xx (R A d) ≤ 1/100 by linarith only [hxx])
      (sub_nonneg.mpr hr.xhi) (by norm_num : (0:ℝ) ≤ 61/67)]
  have hn := var_nonneg _ (T_normal A d hb)
  have h₆ : s*(1-xx (R A d)) ≤ 12/100000 := by linarith only [h₃,h₄,mul_nonneg h₅ hn]
  constructor
  · linarith only [h₆,mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hr.xhi)]
  · linarith only [h₃,h₄,mul_le_mul_of_nonneg_right h₆ hn,
      mul_nonneg hs0 (sub_nonneg.mpr hr.xhi)]

#print axioms stability
end RA18.Fourth.Spin.Sharp
