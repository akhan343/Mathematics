module
public import FR11.QuinticResultant

/-!
# The twisted product on complex quintics
-/

@[expose] public section
noncomputable section
namespace FR11.Quintic

open Complex Polynomial
open scoped ComplexConjugate

set_option maxHeartbeats 3000000
structure Eqs (b t a d e f u v w j k : ℂ) : Prop where
  one : a + u + b = 0
  two : d + 2*a*u + v = 0
  three : e + d*u + a*v + w = 0
  four : f + e*u + d*v + a*w + j = 0
  five : f*u + e*v + d*w + a*j + k = 0
  six : f*v + e*w + d*j + a*k = 0
  seven : f*w + e*j + d*k = 0
  eight : t*(f*j + e*k) = conj t
  nine : f*k + b*(f*j + e*k) = 0

variable {c b t a d e f u v w j k : ℂ}

private theorem scaled (hc : GoodAngle c) (ht : t ≠ 0) (ha : a ≠ 0)
    (p q r : ℂ) (h : Eqs 0 t a (a^2*p) (a^3*q) (a^4*r) u v w j k) :
    (c^2 * (t*(a^2*p*v))).im ≠ 0 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  have hu : u = -a := by linear_combination h1
  subst u
  have hv : v = a^2*(2-p) := by linear_combination h2
  subst v
  have hw : w = a^3*Y3 p q := by unfold Y3; linear_combination h3
  subst w
  have hj : j = a^4*Y4 p q r := by unfold Y4; unfold Y3 at h4; linear_combination h4
  subst j
  have hk : k = a^5*Y5 p q r := by unfold Y5; unfold Y4 Y3 at h5; linear_combination h5
  subst k
  have ha6 : Y5 p q r + p*Y4 p q r + q*Y3 p q + r*(2-p) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 6 ha)
    linear_combination h6
  have ha7 : p*Y5 p q r + q*Y4 p q r + r*Y3 p q = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 7 ha)
    linear_combination h7
  have ha9 : r * Y5 p q r = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 9 ha)
    linear_combination h9
  obtain ⟨hp,hs,hp',hq',hr'⟩ := (mul_eq_zero.mp ha9).elim
    (case3 p q r ha6 ha7) (case4 p q r ha6 ha7)
  apply hc.avoid ht h8 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) hp)
    (mul_ne_zero (pow_ne_zero _ ha) hs))
  rw [show (a^2*p*(a^2*(2-p)))^2 / (a^4*r*(a^4*Y4 p q r) + a^3*q*(a^5*Y5 p q r)) =
      (p*(2-p))^2 / (r*Y4 p q r + q*Y5 p q r) by
    rw [show (a^2*p*(a^2*(2-p)))^2 = a^8*(p*(2-p))^2 by ring,
      show a^4*r*(a^4*Y4 p q r) + a^3*q*(a^5*Y5 p q r) =
        a^8*(r*Y4 p q r + q*Y5 p q r) by ring, mul_div_mul_left _ _ (pow_ne_zero _ ha)]]
  unfold Y4 Y5
  alg_num

theorem at_zero (hc : GoodAngle c) (ht : t ≠ 0)
    (h : Eqs 0 t a d e f u v w j k) (hz : (c^2*(t*(d*v))).im = 0) :
    a = 0 ∧ d = 0 ∧ e = 0 ∧ u = 0 ∧ v = 0 ∧ w = 0 ∧ j = -f ∧ k = 0 ∧ f ≠ 0 := by
  by_cases ha : a = 0
  case neg =>
    have hn := scaled (u := u) (v := v) (w := w) (j := j) (k := k)
      hc ht ha (d/a^2) (e/a^3) (f/a^4)
    simp only [mul_div_cancel₀ _ (pow_ne_zero _ ha)] at hn
    exact False.elim (hn h hz)
  subst a
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  have hu : u = 0 := by linear_combination h1
  subst u
  have hv : v = -d := by linear_combination h2
  subst v
  have hw : w = -e := by linear_combination h3
  subst w
  have hj : j = d^2-f := by linear_combination h4
  subst j
  have hk : k = 2*d*e := by linear_combination h5
  subst k
  have he : e = 0 := by
    by_contra hn
    have hd : d ≠ 0 := by
      intro h0
      apply pow_ne_zero 2 hn
      rw [h0] at h6
      linear_combination -h6
    have hf : f = 0 := by
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hd) hn)
      linear_combination h9
    rw [hf] at h7
    apply mul_ne_zero (pow_ne_zero 2 hd) hn
    linear_combination h7 / 3
  subst e
  have hd : d = 0 := by
    by_contra hn
    have hf : f = d^2/2 := by
      apply mul_left_cancel₀ hn
      linear_combination -h6/2
    rw [hf] at h8
    apply hc.avoid ht h8 (mul_ne_zero hn (neg_ne_zero.mpr hn)) _ hz
    rw [show (d * -d)^2 / (d^2/2*(d^2-d^2/2) + 0*(2*d*0)) = 4 by
      rw [show d^2/2*(d^2-d^2/2) + 0*(2*d*0) = d^4/4 by ring]
      field_simp]
    exact alg_int 4
  subst d
  have hf : f ≠ 0 := by intro h; apply ht; simpa [h] using h8.symm
  simp [hf]

end FR11.Quintic
