module

public import Mathlib

/-!
# Coefficient margins for Colbrook's twelve measurements

This independent derivation uses the rational parameters of Colbrook's
September 2026 construction. Expanding the two products before estimating
their moduli simplifies the bounds. The three cases below are exhaustive by
the coefficient eliminations at the end of the file.
-/

@[expose] public section
noncomputable section
namespace FR11.Colbrook
open Complex
open scoped ComplexConjugate

def b : ℂ := 5/12
def c : ℂ := 9 + 2*I

theorem c_sq : c^2 = 77 + 36*I := by
  rw [c, add_sq, mul_pow, I_sq]
  ring

theorem c_sq_norm : ‖c^2‖ = 85 := by
  rw [norm_pow, Complex.sq_norm, c]
  norm_num [Complex.normSq_apply]

/-- Imaginary axis forced by the negative square relation. -/
theorem imag_axis (t w : ℂ) (h : w^2 = -(t * conj t)) :
    w = I * ‖t‖ ∨ w = -(I * ‖t‖) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [h, mul_pow, I_sq, neg_one_mul, mul_conj, normSq_eq_norm_sq, ofReal_pow]

theorem real_axis (t w : ℂ) (h : w^2 = t * conj t) :
    w = ‖t‖ ∨ w = -(‖t‖ : ℂ) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [h, mul_conj, normSq_eq_norm_sq, ofReal_pow]

theorem imag_main (t w : ℂ) (h : w^2 = -(t * conj t)) :
    |(c^2 * w).im| = 77 * ‖t‖ := by
  rw [c_sq]
  rcases imag_axis t w h with rfl | rfl <;>
    norm_num [Complex.mul_im, Complex.mul_re, abs_mul]

theorem real_main (t w : ℂ) (h : w^2 = t * conj t) :
    |(c^2 * w).im| = 36 * ‖t‖ := by
  rw [c_sq]
  rcases real_axis t w h with rfl | rfl <;>
    norm_num [Complex.mul_im, Complex.mul_re, abs_mul]

theorem unit_of_sq (t w : ℂ) (ht : t ≠ 0) (h : (t*w)^2 = -(t * conj t) ∨
    (t*w)^2 = t * conj t) : ‖w‖ = 1 := by
  have h₀ : ‖t * w‖ = ‖t‖ := by
    rcases h with e | e
    · rcases imag_axis t (t*w) e with h | h <;> rw [h] <;> simp
    · rcases real_axis t (t*w) e with h | h <;> rw [h] <;> simp
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr ht)
  rw [← norm_mul, h₀, mul_one]

theorem by_error (t z z₀ : ℂ) (M E : ℝ)
    (h₀ : |(c^2 * t * z₀).im| = M * ‖t‖)
    (he : ‖z - z₀‖ ≤ E) (hm : 385/144 + 85 * E ≤ M) :
    385/144 * ‖t‖ ≤ |(c^2 * t * z).im| := by
  have hb : |(c^2 * t * z).im - (c^2 * t * z₀).im| ≤ 85 * ‖t‖ * E := by
    rw [← sub_im, ← mul_sub]
    apply (abs_im_le_norm _).trans
    rw [norm_mul, norm_mul, c_sq_norm]
    gcongr
  have ha := abs_sub_abs_le_abs_sub (c^2 * t * z₀).im (c^2 * t * z).im
  rw [h₀, abs_sub_comm] at ha
  linarith [mul_le_mul_of_nonneg_right hm (norm_nonneg t)]

/-- Both fixed roots occur in the first cubic. -/
theorem together (t u : ℂ) (ht : t ≠ 0) (h : (t*(u^2))^2 = -(t * conj t)) :
    385/144 * ‖t‖ ≤
    |(c^2 * t * ((-b-u + b*u/12) * (u+u^2/12+u^3/5))).im| := by
  have hu : ‖u‖ = 1 := by
    have e := unit_of_sq t (u^2) ht (Or.inl h)
    rw [norm_pow] at e
    nlinarith [norm_nonneg u]
  apply by_error t _ (-(u^2)) 77 (5/12 + 283/1728 + 139/720) _ _ (by norm_num)
  · rw [mul_neg, neg_im, abs_neg, mul_assoc]
    exact imag_main _ _ h
  · have e : (-b-u + b*u/12) * (u+u^2/12+u^3/5) - -(u^2) =
        -(5/12*u + 283/1728*u^3 + 139/720*u^4) := by unfold b; ring
    rw [e, norm_neg]
    refine (norm_add_le _ _).trans ?_
    have h' := norm_add_le (5/12*u) (283/1728*u^3)
    norm_num [norm_mul, norm_div, norm_pow, hu] at h' ⊢
    linarith

/-- The two rotating roots in the first cubic are adjacent. -/
theorem adjacent (t s p : ℂ) (ht : t ≠ 0) (h : (t*p)^2 = t * conj t)
    (hs : s^2 = 2*p) :
    385/144 * ‖t‖ ≤
    |(c^2 * t * ((-s + p/12) * ((1-b/12)*s-b))).im| := by
  have hp := unit_of_sq t p ht (Or.inr h)
  have hn := congrArg norm hs
  rw [norm_pow, norm_mul, hp, Complex.norm_ofNat, mul_one] at hn
  have h₁ : ‖s‖ ≤ 3/2 := by nlinarith
  have h₂ : ‖s‖ ^ 3 ≤ 3 := by rw [pow_succ, hn]; linarith
  apply by_error t _ (-(283/144)*p) (283/144*36)
    (5/12*(3/2)+139/3456*3) _ _ (by norm_num)
  · have e : c^2 * t * (-(283/144)*p) = -(283/144 : ℝ) • (c^2 * (t*p)) := by
      rw [Complex.real_smul]
      push_cast
      ring
    rw [e, Complex.smul_im, smul_eq_mul, abs_mul, real_main _ _ h]
    norm_num
    ring
  · have e : (-s + p/12) * ((1-b/12)*s-b) - -(283/144)*p =
        5/12*s + 139/3456*s^3 := by
      unfold b
      rw [show p = s^2/2 by linear_combination -hs/2]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    norm_num [norm_mul, norm_div, norm_pow]
    linarith

/-- The two rotating roots in the first cubic are opposite. -/
theorem opposite (t p : ℂ) (h : (t*p)^2 = -(t * conj t)) :
    385/144 * ‖t‖ ≤ |(c^2 * t * ((p/12) * (-b))).im| := by
  have e : c^2 * t * ((p/12) * (-b)) = -(5/144 : ℝ) • (c^2 * (t*p)) := by
    rw [Complex.real_smul]
    unfold b
    push_cast
    ring
  rw [e, Complex.smul_im, smul_eq_mul, abs_mul, imag_main _ _ h]
  norm_num
  linarith


private theorem separate (t s p q : ℂ) (ht : t ≠ 0)
    (hpq : p+q = s^2) (hd : s*(p-q) = 0) (hk : t*(p*q) = conj t) :
    385/144 * ‖t‖ ≤ |(c^2 * t * ((-s + p/12) * ((1-b/12)*s-b))).im| := by
  rcases mul_eq_zero.mp hd with h | h
  · subst s
    rw [show q = -p by linear_combination hpq] at hk
    have hi : (t*p)^2 = -(t * conj t) := by linear_combination -t * hk
    simpa using opposite t p hi
  · have he := sub_eq_zero.mp h
    subst q
    exact adjacent t s p ht (by linear_combination t * hk) (by linear_combination -hpq)

private theorem separated_coeffs (t x y u v w h : ℂ) (ht : t ≠ 0) (hk : t*h = conj t)
    (e₅ : x+u = -b) (e₄ : y+x*u+v = 0) (e₃ : w+x*v+y*u = 0)
    (e₁ : y*w = -b*h) (hb : b^3+u*b^2+v*b+w = 0) :
    385/144 * ‖t‖ ≤ |(c^2 * t * ((x+y/12)*(u+v/12+w/5))).im| := by
  let s := -x
  let q := v+b*s
  have hu : u = s-b := by unfold s; linear_combination e₅
  have hw : w = -b*q := by unfold q s; linear_combination hb - b^2*e₅
  have hv : v = q-b*s := by unfold q; ring
  have hx : x = -s := by simp [s]
  have hpq : y+q = s^2 := by
    rw [hu, hv, hx] at e₄
    linear_combination e₄
  have hd : s*(y-q) = 0 := by
    rw [hu, hw, hv, hx] at e₃
    linear_combination e₃ + b*hpq
  have hk' : t*(y*q) = conj t := by
    rw [hw] at e₁
    unfold b at e₁
    linear_combination hk - 12/5*t*e₁
  have he : u+v/12+w/5 = (1-b/12)*s-b := by rw [hu,hv,hw]; unfold b; ring
  rw [he, hx]
  exact separate t s y q ht hpq hd hk'

/-- Elimination after making the two factors monic, with the factor vanishing
at zero written first. The equations are the five middle coefficients. -/
theorem margin (t x y u v w h : ℂ) (ht : t ≠ 0) (hk : t*h = conj t)
    (e₅ : x+u = -b) (e₄ : y+x*u+v = 0) (e₃ : w+x*v+y*u = 0)
    (e₂ : y*v+x*w = h) (e₁ : y*w = -b*h) :
    385/144 * ‖t‖ ≤ |(c^2 * t * ((x+y/12)*(u+v/12+w/5))).im| := by
  have hb : (b^2+x*b+y) * (b^3+u*b^2+v*b+w) = 0 := by
    linear_combination b^4*e₅ + b^3*e₄ + b^2*e₃ + b*e₂ + e₁
  rcases mul_eq_zero.mp hb with hb | hb
  · have hx : x = -b-u := by linear_combination e₅
    have hy : y = b*u := by linear_combination hb - b*e₅
    have hv : v = u^2 := by linear_combination e₄ - hy - u*e₅
    have hw : w = u^3 := by rw [hx,hy,hv] at e₃; linear_combination e₃
    rw [hx,hy,hv,hw] at e₂ ⊢
    exact together t u ht (by linear_combination -t*hk - t^2*e₂)
  · exact separated_coeffs t x y u v w h ht hk e₅ e₄ e₃ e₁ hb

#print axioms margin
end FR11.Colbrook
