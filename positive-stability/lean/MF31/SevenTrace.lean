module

public import MF31.SevenRatio
public import MF31.SevenCoeffs
public import MF31.SevenCriterion
import all MF31.SevenRatio
import all MF31.Dsmall

/-! # Trace and second Hurwitz determinant gaps at order seven -/
@[expose] public section
namespace MF31.Conditional
open Matrix
noncomputable section
local notation "M" => Matrix (Fin 7) (Fin 7) ℝ

namespace TraceGap
private theorem algebra {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hf : 0 < f)
    (h₁ : 2*b < a^2) (h₂ : 2*a*c < b^2 + 2*d) (h₃ : 2*b*d+2*f < c^2+2*a*e)
    (hw : a*e*4 < c^2) (hx : b*c < a*d) : a*b < c ∧ 3*a*c < 4*d := by
  have hbd : 4*b*d < 3*c^2 := by linarith
  have hbc : 4*b^2 < 3*a*c := by
    apply (mul_lt_mul_iff_left₀ hc).mp
    linarith only [mul_lt_mul_of_pos_left hx hb,mul_lt_mul_of_pos_left hbd ha]
  have hd : 5*a*c < 8*d := by linarith
  have hw' : 5*a*b < 6*c := by
    apply (mul_lt_mul_iff_left₀ hc).mp
    linarith only [mul_lt_mul_of_pos_left hd hb,hbd]
  have hquad : 0 < (c-a*b)*(3*c-a*b) := by
    linarith only [mul_lt_mul_of_pos_left h₂ hb,hbd,
      mul_lt_mul_of_pos_left h₁ (sq_pos_of_pos hb)]
  have h : a*b < c :=
    sub_pos.mp (pos_of_mul_pos_left hquad (by linarith))
  exact ⟨h,by linarith only [h₂,mul_lt_mul_of_pos_left h₁ hb,
    mul_lt_mul_of_pos_left h ha]⟩

private theorem pos (A : M) (h : IsP A) (k : ℕ) (hk : k ≤ 7) :
    0 < minors A k := by
  rw [minors_eq _ _ hk]
  exact Spectral.coeff_pos h _ (by omega)

private theorem window (A : M) (h : IsP2 A) (hu : ¬ Stable A) :
    A.trace * minors A 5 * 4 < (minors A 3)^2 := by
  obtain ⟨t,T,ht,_,hp,_⟩ := Ratio.windows A h hu
  unfold Ratio.P at hp
  have ha := pos A h.1 1 (by decide)
  rw [first_minor] at ha
  have hn : 0 < minors A 3*t - A.trace*t^2 - minors A 5 := by
    apply (mul_lt_mul_iff_right₀ ht).mp
    linarith only [hp]
  linarith only [mul_pos ha hn,sq_nonneg (minors A 3 - 2*A.trace*t)]


theorem bad (A : M) (h : IsP2 A) (hu : ¬ Stable A) :
    A.trace * minors A 2 < minors A 3 ∧ 3*A.trace*minors A 3 < 4*minors A 4 := by
  obtain ⟨h₁,h₂,h₃⟩ := square_bounds A h
  rw [first_minor] at h₁ h₂ h₃
  exact algebra (first_minor A ▸ pos A h.1 1 (by decide)) (pos A h.1 2 (by decide))
    (pos A h.1 3 (by decide)) (pos A h.1 6 (by decide)) h₁ h₂ h₃
    (window A h hu) (Ratio.gap A h hu)

theorem reverse_bad (A : M) (h : IsP2 A) (hu : ¬ Stable A) : ¬ Stable A⁻¹ := by
  intro hs
  have hi := stable_inv _ h.inv.1 hs
  have hh : (A⁻¹)⁻¹ = A := inv_eq_right_inv
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (DSmall.full_pos h.1).ne'))
  rw [hh] at hi
  exact hu hi

def ratio (A : M) := minors A 4 / (A.trace * minors A 3)

theorem lower (A : M) (h : IsP2 A) (hu : ¬ Stable A) :
    3/4 < ratio A := by
  have ha := pos A h.1 1 (by decide)
  rw [first_minor] at ha
  rw [ratio,lt_div_iff₀ (mul_pos ha (pos A h.1 3 (by decide)))]
  linarith only [(bad A h hu).2]

theorem cancel (A : M) (h : IsP2 A) :
    ratio A * ratio A⁻¹ * (A.trace*A⁻¹.trace) = 1 := by
  have h₁ := pos A h.1 1 (by decide)
  have h₂ := pos A⁻¹ h.inv.1 1 (by decide)
  rw [first_minor] at h₁ h₂
  have h₃ := pos A h.1 3 (by decide)
  have h₄ := pos A⁻¹ h.inv.1 3 (by decide)
  have eq₃ : A.det * minors A⁻¹ 3 = minors A 4 := minors_inv A h.1 3 (by decide)
  have eq₄ : A.det * minors A⁻¹ 4 = minors A 3 := minors_inv A h.1 4 (by decide)
  unfold ratio
  field_simp
  rw [← eq₃,← eq₄]
  ring

theorem rough (A : M) (h : IsP2 A) (hu : ¬ Stable A) :
    9*(A.trace*A⁻¹.trace) < 16 := by
  have ha := pos A h.1 1 (by decide)
  have hb := pos A⁻¹ h.inv.1 1 (by decide)
  rw [first_minor] at ha hb
  have hu' := reverse_bad A h hu
  have hr := lower A h hu
  have hr' := lower _ h.inv hu'
  have hh := mul_lt_mul hr hr'.le (by norm_num) (by linarith : 0 ≤ ratio A)
  linarith only [mul_lt_mul_of_pos_right hh (mul_pos ha hb),cancel A h]

end TraceGap

theorem seven_hurwitz (A : M) (hp : IsP2 A) :
    Stable A ↔ minors A 3 ≤ A.trace * minors A 2 := by
  constructor
  · intro hs
    have ht := all_sum_lt A hp hs 3 (by decide) (by decide)
    have hi := TraceGap.pos A hp.1 3 (by decide)
    norm_num at ht
    linarith
  exact fun he => by_contra fun hn => (TraceGap.bad A hp hn).1.not_ge he


namespace TraceGap

private theorem local_bounds {a b c d u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : u*a*c = d)
    (h₁ : 2*b < a^2) (h₂ : 2*a*c < b^2+2*d) :
    4*c*(1-u) < a*b ∧ 8*c*(1-u) < a^3 := by
  have ht : 4*c*(1-u) < a*b := by
    apply (mul_lt_mul_iff_right₀ ha).mp
    linarith only [hu,h₂,mul_lt_mul_of_pos_left h₁ hb]
  exact ⟨ht,by linarith only [ht,mul_lt_mul_of_pos_left h₁ ha]⟩

private def test (u p : ℝ) := 8*u*(1-u)+64*p*(2*p-1)*(u-p)*(1-u)

private theorem test_low {a b c d e f g j k u v p : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hf : 0 < f) (hj : 0 < j)
    (h₁ : 4*c*(1-u) < a*b) (h₂ : 8*c*(1-u) < a^3)
    (h₃ : 8*k*(1-v) < j^3)
    (h₄ : 2*b*d+2*f < c^2+2*a*e) (h₅ : 2*e < g*j^2)
    (hd : u*a*c = d) (hd' : g*k = d) (hf' : g*j = f)
    (hu : 3/4 < u) (hp : 1/2 < p) (hp' : p*(a*j) = 1)
    (hu' : u < 1) (hpv : p = u*v) : 17/20 < u ∧ test u p < 1 := by
  have hpu : 0 < u := by linarith
  have hpp : 0 < p := by linarith
  have hab : 8*u*(1-u)*c^2 < 2*b*d := by
    linarith only [mul_lt_mul_of_pos_right h₁ (mul_pos hpu hc),congrArg (b * ·) hd]
  have hae : 2*a*e*p < f := by
    linarith only [mul_lt_mul_of_pos_left h₅ (mul_pos ha hpp),congrArg (g*j * ·) hp',hf']
  have hcc : 64*c*k*(1-u)*(1-v)*p^3 < 1 := by
    have hm := mul_lt_mul h₃ h₂.le (mul_pos (by positivity : 0 < 8*c) (sub_pos.mpr hu'))
      (show 0 ≤ j^3 by positivity)
    linarith only [mul_lt_mul_of_pos_right hm (pow_pos hpp 3),congrArg (· ^ 3) hp']
  have hf₀ : u*c = p*f*k := by
    linarith only [congrArg (p*j * ·) hd,congrArg (p*j * ·) hd',
      congrArg (p*k * ·) hf',congrArg (u*c * ·) hp']
  have hff : 64*p^2*(u-p)*(1-u)*c^2 < f := by
    have hsq : u-p = u*(1-v) := by rw [hpv]; ring
    rw [hsq]
    linarith only [mul_lt_mul_of_pos_left hcc hf,
      congrArg (64*p^2*(1-u)*(1-v)*c * ·) hf₀]
  have hhi : 8*u*(1-u)<1 := by
    apply (mul_lt_mul_iff_right₀ (mul_pos hpp (sq_pos_of_pos hc))).mp
    linarith only [mul_lt_mul_of_pos_left hab hpp,hae,mul_lt_mul_of_pos_left h₄ hpp,
      mul_lt_mul_of_pos_left hp hf]
  refine ⟨?_,?_⟩
  · by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr hn)]
  apply (mul_lt_mul_iff_right₀ (mul_pos hpp (sq_pos_of_pos hc))).mp
  unfold test
  linarith only [mul_lt_mul_of_pos_left hab hpp,hae,mul_lt_mul_of_pos_left h₄ hpp,
    mul_lt_mul_of_pos_left hff (show 0 < 2*p-1 by linarith)]


private def cubic (x : ℝ) := 8*x^3-4*x^2-4*x+1

private theorem mono {x y : ℝ} (hx : 3/4 ≤ x) (h : x ≤ y) : cubic x ≤ cubic y := by
  have hh : 0 < 8*(y^2+y*x+x^2)-4*(x+y)-4 := by
    nlinarith [mul_nonneg (show 0 ≤ x-3/4 by linarith) (show 0 ≤ y-3/4 by linarith),
      sq_nonneg (x-3/4),sq_nonneg (y-3/4)]
  unfold cubic
  linarith only [mul_nonneg (sub_nonneg.mpr h) hh.le]

open Real
private theorem cosine : cubic (cos (π/7)) = 0 ∧ 9/10 < cos (π/7) ∧ cos (π/7) < 91/100 := by
  have h : 3/4 < cos (π/7) := by
    have hp := pi_pos
    have hc := cos_lt_cos_of_nonneg_of_le_pi (x := π/7) (y := π/6)
      (by positivity) (by linarith) (by linarith)
    rw [cos_pi_div_six] at hc
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),sqrt_nonneg (3:ℝ)]
  have hc : cubic (cos (π/7)) = 0 := by
    have he : cos (2*(2*(π/7))) = -cos (3*(π/7)) := by
      rw [show 2*(2*(π/7))=π-3*(π/7) by ring,cos_pi_sub]
    rw [cos_two_mul,cos_two_mul,cos_three_mul] at he
    apply (mul_eq_zero.mp (show (cos (π/7)+1)*cubic (cos (π/7)) = 0 by
      unfold cubic; linarith only [he])).resolve_left
    linarith
  refine ⟨hc,?_,?_⟩
  · by_contra! hn
    have := mono h.le hn
    rw [hc] at this
    norm_num [cubic] at this
  · by_contra! hn
    have := mono (by norm_num) hn
    rw [hc] at this
    norm_num [cubic] at this

private theorem endpoint (z : ℝ) (hl : 3/4 < z) (hr : z ≤ cos (π/7)) :
    1 ≤ test z (z^2) := by
  have h := mono hl.le hr
  rw [cosine.1] at h
  have hn : 8*z^3-8*z^2-2*z+1 < 0 := by
    linarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1-z by linarith [cosine.2.2])]
  have hp : 0 < 2*z-1 := by linarith
  have hh := mul_nonneg hp.le (mul_nonneg_of_nonpos_of_nonpos hn.le h)
  unfold cubic at hh
  unfold test
  linarith only [hh]


private theorem concave (u z : ℝ) (hu : 17/20 < u) (hz : u ≤ z) (hr : z ≤ cos (π/7)) :
    1 ≤ test u (z^2) := by
  have hl : 3/4 < z := by linarith
  have he := endpoint z hl hr
  have h₀ : 1/2 < z^2 := by nlinarith
  have h₁ : z^2 < 83/100 := by nlinarith [cosine.2.2]
  have h₂ : z^2 < u := by linarith
  have ha : 1 < test (z^2) (z^2) := by
    unfold test
    nlinarith [mul_nonneg (sub_nonneg.mpr h₀.le) (sub_nonneg.mpr h₁.le)]
  apply (mul_le_mul_iff_right₀ (show 0 < z-z^2 by linarith)).mp
  have hq : 0 < 8+64*z^2*(2*z^2-1) := by
    have : 0 < 2*z^2-1 := by linarith
    positivity
  have h₃ := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h₂.le)
  have h₄ := mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hz)
  have h₅ := mul_nonneg (mul_nonneg (sub_nonneg.mpr h₂.le) (sub_nonneg.mpr hz))
    (mul_pos (show 0 < z-z^2 by linarith) hq).le
  unfold test at *
  linarith only [h₃,h₄,h₅]


private theorem loc (A : M) (h : IsP2 A) :
    4*minors A 3*(1-ratio A) < A.trace * minors A 2 ∧
    8*minors A 3*(1-ratio A) < A.trace^3 := by
  have ha := pos A h.1 1 (by decide)
  have hc := pos A h.1 3 (by decide)
  obtain ⟨h₁,h₂,_⟩ := square_bounds A h
  rw [first_minor] at ha h₁ h₂
  apply local_bounds ha (pos A h.1 2 (by decide)) _ h₁ h₂
  unfold ratio
  field_simp

private theorem ordered (A : M) (h : IsP2 A) (hu : ¬Stable A) (hle : ratio A ≤ ratio A⁻¹) :
    cos (π/7)^2 * (A.trace * A⁻¹.trace) < 1 := by
  let u := ratio A
  let v := ratio A⁻¹
  let p := u*v
  have hu' : 3/4 < u := lower A h hu
  have hv : 3/4 < v := lower _ h.inv (reverse_bad A h hu)
  have hpu : 0 < u := by linarith
  have hp : 1/2 < p := by
    unfold p
    nlinarith
  have hp' : p * (A.trace * A⁻¹.trace) = 1 := cancel A h
  have ha := pos A h.1 1 (by decide)
  have hj := pos A⁻¹ h.inv.1 1 (by decide)
  rw [first_minor] at ha hj
  by_contra! hn
  have hr : p ≤ cos (π/7)^2 := (mul_le_mul_iff_left₀ (mul_pos ha hj)).mp (hp'.trans_le hn)
  let z := √p
  have hz : z^2 = p := Real.sq_sqrt (by linarith)
  have hzn : 0 ≤ z := Real.sqrt_nonneg _
  have hzu : u ≤ z := by
    change u ≤ v at hle
    have hsq : u^2 ≤ p := by unfold p; nlinarith
    nlinarith
  have hzr : z ≤ cos (π/7) := by nlinarith [cosine.2.1]
  have hl : u < 1 := by linarith [cosine.2.2]
  obtain ⟨_,_,h₄⟩ := square_bounds A h
  have hh := (square_bounds _ h.inv).1
  rw [first_minor] at hh h₄
  have he : 2*minors A 5 < A.det*A⁻¹.trace^2 := by
    have he' : A.det*minors A⁻¹ 2 = minors A 5 := minors_inv A h.1 2 (by decide)
    linarith only [he',mul_lt_mul_of_pos_left hh (DSmall.full_pos h.1)]
  have hq : A.det*A⁻¹.trace = minors A 6 := by
    rw [← first_minor]; exact minors_inv A h.1 1 (by decide)
  have hc := pos A h.1 3 (by decide)
  have hd : u*A.trace*minors A 3 = minors A 4 := by unfold u ratio;field_simp
  have hh' : A.det*minors A⁻¹ 3 = minors A 4 := minors_inv A h.1 3 (by decide)
  obtain ⟨hmin,ht⟩ := test_low ha hc (pos A h.1 6 (by decide)) hj (loc A h).1 (loc A h).2
    (loc _ h.inv).2 h₄ he hd hh' hq hu' hp hp' hl rfl
  exact ht.not_ge (hz ▸ concave u z hmin hzu hzr)

theorem sharp (A : M) (h : IsP2 A) (hu : ¬Stable A) :
    cos (π/7)^2 * (A.trace * A⁻¹.trace) < 1 := by
  rcases le_total (ratio A) (ratio A⁻¹) with ha|ha
  · exact ordered A h hu ha
  have hh : (A⁻¹)⁻¹ = A := inv_eq_right_inv
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (DSmall.full_pos h.1).ne'))
  have hi := ordered A⁻¹ h.inv (reverse_bad A h hu) (by rwa [hh])
  rwa [hh,mul_comm A⁻¹.trace] at hi
end TraceGap


open Real

theorem seven_trace_gap (A : M) (h : IsP2 A) :
    (Stable A ∧ 7 < A.trace * A⁻¹.trace) ∨
    (¬ Stable A ∧ cos (π/7)^2 * (A.trace * A⁻¹.trace) < 1) := by
  by_cases hs : Stable A
  · left
    refine ⟨hs,?_⟩
    have hh := all_sum_lt A h hs 7 (by decide) (by decide)
    have he : minors A 7 = A.det := by
      rw [minors_eq _ _ le_rfl,Nat.sub_self,Polynomial.coeff_zero_eq_eval_zero,Matrix.eval_charpoly,
        map_zero,zero_sub,neg_neg]
    have hq : A.det*A⁻¹.trace = minors A 6 := by
      rw [← first_minor]; exact minors_inv A h.1 1 (by decide)
    rw [he,← hq] at hh
    norm_num at hh
    apply (mul_lt_mul_iff_right₀ (DSmall.full_pos h.1)).mp
    linarith only [hh]
  exact Or.inr ⟨hs,TraceGap.sharp A h hs⟩

theorem seven_trace (A : M) (h : IsP2 A) :
    Stable A ↔ 1 ≤ cos (π/7)^2 * (A.trace * A⁻¹.trace) := by
  rcases seven_trace_gap A h with ⟨hs,hl⟩|⟨hu,hr⟩
  · have hc : 1/2 < cos (π/7)^2 := by nlinarith [TraceGap.cosine.2.1]
    exact iff_of_true hs (by nlinarith)
  exact iff_of_false hu hr.not_ge

end
end MF31.Conditional

#print axioms MF31.Conditional.seven_hurwitz
#print axioms MF31.Conditional.seven_trace_gap
#print axioms MF31.Conditional.seven_trace

