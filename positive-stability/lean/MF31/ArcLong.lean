module

public import MF31.ArcShort

/-! # Two longer arc lengths

We compare arccosine with the required polynomials directly. Near the point of
contact at minus one half, the change of variable to an angular difference
from π/6 allows elementary bounds using only the cubic sine estimate.
-/

@[expose] public section

namespace MF31.Arc
open Real
noncomputable section

set_option maxHeartbeats 900000

private theorem asin_linear {x C : ℝ} (hx : 0 ≤ x) (hl : x < 1) (hc : 0 ≤ C)
    (h : 1 ≤ C^2 * (1-x^2)) : arcsin x ≤ C*x := by
  rw [arcsin_eq_arctan ⟨by linarith,hl⟩]
  have hp : 0 < 1-x^2 := by nlinarith
  have hh : 1 ≤ C*√(1-x^2) := by
    have he : (C*√(1-x^2))^2 = C^2*(1-x^2) := by rw [mul_pow, sq_sqrt hp.le]
    nlinarith [show 0 ≤ C*√(1-x^2) by positivity]
  apply (arctan_le_self (by positivity)).trans
  rw [div_le_iff₀ (by positivity : 0 < √(1-x^2))]
  linarith only [mul_le_mul_of_nonneg_left hh hx]

private theorem acos_linear {x C : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1)
    (h : C^2*(1-x) ≤ 2) : C*(1-x) ≤ arccos x := by
  have hcos := one_sub_sq_div_two_le_cos (x := arccos x)
  rw [cos_arccos hl hu] at hcos
  have hh : (C*(1-x))^2 ≤ arccos x ^ 2 := by
    linarith only [hcos, mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hu)]
  nlinarith [arccos_nonneg x]

/-- Quadratic majorant of the arc kernel at length 0.32. -/
theorem major32 {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1) :
    max (0.32 - arccos x / (2*π)) 0 ≤ 0.071+0.159*x+0.09*x^2 := by
  have hp := pi_gt_d4
  have hq := pi_lt_d4
  apply max_le
  case h₂ => nlinarith [sq_nonneg (x+0.88333), sq_nonneg (x+53/60)]
  rw [sub_le_comm, le_div_iff₀ (by positivity : 0 < 2*π)]
  rcases le_total x 0 with hx | hx
  · have hs := le_sin (x := arcsin x) (by
      have hh := arcsin_le_arcsin hx
      rwa [arcsin_zero] at hh)
    rw [sin_arcsin hl hu] at hs
    rw [arccos_eq_pi_div_two_sub_arcsin]
    linarith only [hp, hs, mul_le_mul_of_nonpos_right hq.le hx,
      mul_nonneg pi_pos.le (sq_nonneg x), hx]
  rcases le_total x 0.2 with h | h
  · have ha := asin_linear hx (by linarith) (C := 1.025) (by norm_num) (by nlinarith)
    rw [arccos_eq_pi_div_two_sub_arcsin]
    linarith only [h, hp, ha, mul_le_mul_of_nonneg_right hp.le hx,
      mul_nonneg pi_pos.le (sq_nonneg x)]
  rcases le_total x 0.4 with h' | h'
  · have ha := asin_linear hx (by linarith) (C := 1.1) (by norm_num) (by nlinarith)
    rw [arccos_eq_pi_div_two_sub_arcsin]
    linarith only [hp, ha, hx, mul_le_mul_of_nonneg_right hp.le hx,
      mul_le_mul_of_nonneg_right hp.le (sq_nonneg x), mul_le_mul_of_nonneg_right h hx]
  rcases le_total x 0.5 with h'' | h''
  · have ha := asin_linear hx (by linarith) (C := 1.16) (by norm_num) (by nlinarith)
    rw [arccos_eq_pi_div_two_sub_arcsin]
    linarith only [hp, ha, hx, mul_le_mul_of_nonneg_right hp.le hx,
      mul_le_mul_of_nonneg_right hp.le (sq_nonneg x), mul_le_mul_of_nonneg_right h' hx]
  have hbound (c : ℝ) (hh : 2*π*(0.249+0.09*x) ≤ c) (hb : c^2*(1-x) ≤ 2) :
      (0.32 - (0.071 + 0.159*x + 0.09*x^2))*(2*π) ≤ arccos x := by
    linarith only [acos_linear hl hu hb, mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hu)]
  rcases le_total x 0.7 with h3 | h3
  · exact hbound 1.97 (by nlinarith) (by linarith)
  · exact hbound 2.14 (by nlinarith) (by linarith)

theorem long32 (x v : ℝ) (hx : -1 ≤ x) (hx' : x ≤ 1) (hv : v ≤ 1)
    (hc : x ≤ v ∨ x = 1) :
    (v-x)*max (0.32 - arccos x / (2*π)) 0 ≤
      0.037*(v-x) + -0.034*x + 0.159*(v*x) +
        -0.069*(x^2-1/2) + -0.09*x^3 + 0*(x^4-3/4*x^2) + 0.034*(v-1) := by
  have hm : (v-x)*max (0.32 - arccos x / (2*π)) 0 ≤
      (v-x)*(0.071+0.159*x+0.09*x^2) := by
    rcases hc with h | h
    · exact mul_le_mul_of_nonneg_left (major32 hx hx') (sub_nonneg.mpr h)
    · rw [h]; norm_num
  linarith only [hm, mul_le_mul_of_nonneg_right hv (sq_nonneg x)]

/-- Linear slope at the contact point −1/2. -/
def slope : ℝ := 2/√3

/-- Cubic correction, chosen so that the lower bound also agrees at 1. -/
def correction : ℝ := 4*(2*π/3-√3)/9

def cubic (x : ℝ) : ℝ := 2*π/3 - slope*(x+1/2) - correction*x*(x+1/2)^2

theorem slope_eq : slope = 2*√3/3 := by
  unfold slope
  field_simp
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem slope_bounds : 1.15 ≤ slope ∧ slope ≤ 1.16 := by
  rw [slope_eq]
  constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    sqrt_nonneg (3:ℝ)]

theorem correction_bounds : 0 ≤ correction ∧ correction ≤ 0.165 := by
  have hs : 1.732 ≤ √(3:ℝ) ∧ √(3:ℝ) ≤ 1.733 := by
    constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      sqrt_nonneg (3:ℝ)]
  unfold correction
  constructor <;> linarith [pi_gt_d4, pi_lt_d4]

theorem cubic_one : cubic 1 = 0 := by
  rw [cubic, slope_eq, correction]
  ring

private theorem acos_cubic_nonneg {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    cubic x ≤ arccos x := by
  obtain ⟨hsl,hsu⟩ := slope_bounds
  obtain ⟨hcl,hcu⟩ := correction_bounds
  have hp := pi_lt_d4
  rcases le_total x 0.55 with h | h
  · have ha := asin_linear hx (by linarith) (C := 1.2) (by norm_num) (by nlinarith)
    rw [cubic, arccos_eq_pi_div_two_sub_arcsin]
    linarith only [hp, hsl, ha, h, mul_le_mul_of_nonneg_right hsl hx,
      mul_nonneg (mul_nonneg hcl hx) (sq_nonneg (x+1/2))]
  have he : cubic x = (slope + correction*(x^2+2*x+9/4))*(1-x) := by
    rw [cubic, slope_eq, correction]
    ring
  rw [he]
  have hh : slope+correction*(x^2+2*x+9/4) ≤ 2.05 := by
    have hb : x^2+2*x+9/4 ≤ 5.25 := by nlinarith
    linarith only [hsu, mul_le_mul hcu hb (by positivity) (by norm_num)]
  exact (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hu)).trans
    (acos_linear (by linarith) hu (by linarith))

private theorem cos_quadratic {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1.1) :
    cos t ≤ 1-0.449*t^2 := by
  have hh : 0.474*t ≤ sin (t/2) := by
    have ht : t^2 ≤ 1.21 := by nlinarith
    linarith only [hl, sin_ge_sub_cube (show 0 ≤ t/2 by positivity),
      mul_le_mul_of_nonneg_right ht hl]
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 0.474*t) hh 2
  rw [sin_sq_eq_half_sub, show 2*(t/2)=t by ring] at hs
  linarith only [hs, sq_nonneg t]

private theorem acos_cubic_nonpos {x : ℝ} (hx : x ≤ 0) (hl : -1 ≤ x) :
    cubic x ≤ arccos x := by
  let y := -x
  let w := arcsin y
  have hy : 0 ≤ y := by unfold y; linarith
  have hu : y ≤ 1 := by unfold y; linarith
  have hs : sin w = y := sin_arcsin (by linarith) hu
  have hw : 0 ≤ w := arcsin_nonneg.mpr hy
  have hw' : w ≤ π/2 := arcsin_le_pi_div_two _
  have he : arccos x = π/2+w := by
    unfold w y
    rw [arccos_eq_pi_div_two_sub_arcsin, arcsin_neg]
    ring
  have hdelta := sq_le_sq.mpr (abs_sin_sub_sin_le w (π/6))
  rw [hs, sin_pi_div_six] at hdelta
  have hc : correction * y * (y-1/2)^2 ≤ 0.165*(w-π/6)^2 := by
    have hc' : correction*y ≤ 0.165 := by
      linarith only [mul_le_mul correction_bounds.2 hu hy (by norm_num)]
    exact mul_le_mul hc' hdelta (sq_nonneg _) (by norm_num)
  have hbound (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1.1) :
      slope/2 * (cos t - 1) ≤ -0.258*t^2 := by
    have hf := cos_quadratic ht ht'
    linarith only [mul_le_mul_of_nonneg_left hf
        (show 0 ≤ slope by linarith [slope_bounds.1]),
      mul_le_mul_of_nonneg_right slope_bounds.1 (sq_nonneg t), sq_nonneg t]
  have hkey : slope*(y-1/2) + 0.165*(w-π/6)^2 ≤ w-π/6 := by
    have hmul : slope*√3 = 2 := div_mul_cancel₀ 2 (by positivity : √(3:ℝ) ≠ 0)
    rcases le_total (π/6) w with ht | ht
    · let t := w-π/6
      have ht0 : 0 ≤ t := sub_nonneg.mpr ht
      have ht1 : t ≤ 1.1 := by unfold t; linarith [pi_lt_d4]
      have ht2 : y = cos t/2 + √3/2*sin t := by
        rw [← hs, show w = t+π/6 by unfold t; ring, sin_add, sin_pi_div_six, cos_pi_div_six]
        ring
      change slope*(y-1/2) + 0.165*t^2 ≤ t
      linarith only [hbound t ht0 ht1, sin_le ht0, congrArg (fun r : ℝ => r*sin t) hmul,
        congrArg (fun r : ℝ => slope*r) ht2, sq_nonneg t]
    · let t := π/6-w
      have ht0 : 0 ≤ t := sub_nonneg.mpr ht
      have ht1 : t ≤ 0.55 := by unfold t; linarith [pi_lt_d4]
      have ht2 : y = cos t/2 - √3/2*sin t := by
        rw [← hs, show w = π/6-t by unfold t; ring, sin_sub, sin_pi_div_six, cos_pi_div_six]
        ring
      rw [show w-π/6 = -t by unfold t; ring]
      linarith only [hbound t ht0 (by linarith), sin_ge_sub_cube ht0,
        congrArg (fun r : ℝ => r*sin t) hmul, congrArg (fun r : ℝ => slope*r) ht2,
        mul_le_mul_of_nonneg_right ht1 (sq_nonneg t), sq_nonneg t]
  rw [he, cubic]
  unfold y at hc hkey
  linarith only [hc,hkey]

theorem acos_cubic {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1) :
    cubic x ≤ arccos x := by
  rcases le_total x 0 with hx | hx
  · exact acos_cubic_nonpos hx hl
  · exact acos_cubic_nonneg hx hu

theorem cubic_cap {x : ℝ} (hl : -1 ≤ x) :
    cubic x ≤ 0.44*(2*π) := by
  unfold cubic
  obtain ⟨hsl,hsu⟩ := slope_bounds
  obtain ⟨hcl,hcu⟩ := correction_bounds
  rcases le_total x 0 with hx | hx
  · have hsq : (x+1/2)^2 ≤ 0.25 := by nlinarith
    have hprod := mul_le_mul (show -x ≤ 1 by linarith) hsq (sq_nonneg _) (by norm_num)
    have hprod' := mul_le_mul_of_nonneg_left hprod hcl
    have hpos : 0 ≤ slope := by linarith
    linarith only [pi_gt_d4, hsu, hcu, hprod', mul_le_mul_of_nonneg_left hl hpos]
  · linarith only [pi_gt_d4, hsl, mul_nonneg (mul_nonneg hcl hx) (sq_nonneg (x+1/2)),
      mul_nonneg (show 0 ≤ slope by linarith) hx]

/-- The last row is sharp at the contact point and at the diagonal. -/
theorem long44 (x v : ℝ) (hx : -1 ≤ x) (hx' : x ≤ 1) (hv : v ≤ 1)
    (hc : x ≤ v ∨ x = 1) :
    (v-x)*max (0.44 - arccos x / (2*π)) 0 ≤
      (0.44-1/3)*(v-x) + (-0.5*slope/(2*π))*x +
      ((slope+correction/4)/(2*π))*(v*x) + (-slope/(2*π))*(x^2-1/2) +
      0*x^3 + (-correction/(2*π))*(x^4-3/4*x^2) +
      ((0.5*slope-correction)/(2*π))*(v-1) := by
  have hm : (v-x)*max (0.44 - arccos x / (2*π)) 0 ≤
      (v-x)*(0.44-cubic x/(2*π)) := by
    rcases hc with h | h
    · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
      refine max_le (sub_le_sub_left ?_ _) (sub_nonneg.mpr ?_)
      · exact div_le_div_of_nonneg_right (acos_cubic hx hx') (by positivity)
      · exact (div_le_iff₀ (by positivity : 0 < 2*π)).mpr (cubic_cap hx)
    · rw [h, cubic_one, arccos_one]; norm_num
  refine hm.trans ?_
  have hx3 : -1 ≤ x^3 := by
    linarith only [mul_nonneg (show 0 ≤ x+1 by linarith)
      (show 0 ≤ x^2-x+1 by nlinarith [sq_nonneg (x-1/2)])]
  have ha := mul_nonneg correction_bounds.1
    (mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ x^3+1 by linarith))
  have hb := mul_nonneg correction_bounds.1 (mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg x))
  unfold cubic
  field_simp
  linarith only [ha, hb]

end
end MF31.Arc
