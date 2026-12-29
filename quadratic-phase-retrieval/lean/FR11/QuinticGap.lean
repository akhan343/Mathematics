module
public import FR11.QuinticBase

/-!
# The twisted product on complex quintics
-/

@[expose] public section
noncomputable section
namespace FR11.Quintic

open Complex Polynomial
open scoped ComplexConjugate

set_option maxHeartbeats 3000000

def det3 (A B C D E F G H J : ℂ) := A*(E*J-F*H) + B*(F*G-D*J) + C*(D*H-E*G)

theorem cramer {A B C D E F G H J x y z : ℂ}
    (h : det3 A B C D E F G H J ≠ 0)
    (h₁ : A*x+B*y+C*z = 0) (h₂ : D*x+E*y+F*z = 0) (h₃ : G*x+H*y+J*z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨mul_left_cancel₀ h ?_, mul_left_cancel₀ h ?_, mul_left_cancel₀ h ?_⟩ <;> unfold det3
  · linear_combination (E*J-F*H)*h₁ + (C*H-B*J)*h₂ + (B*F-C*E)*h₃
  · linear_combination (F*G-D*J)*h₁ + (A*J-C*G)*h₂ + (C*D-A*F)*h₃
  · linear_combination (D*H-E*G)*h₁ + (B*G-A*H)*h₂ + (A*E-B*D)*h₃

def minor (b f u v w j k : ℂ) :=
  det3 (f*(f-j-b*w)) (f*(-w-b*v)) (f*(-v-b*u)+b*k)
    (k-2*f*u) (j-f) w (-f*v) (k-f*u) (j-f)

def sep (c b t d f v j k : ℂ) :=
  (c^2 * (t*((d+b^3+b^2*f)*(v+b^3+b^2*j+b*k)))).im

def Gap (c b t d f u v w j k : ℂ) : Prop :=
  sep c b t d f v j k ≠ 0 ∨
    (minor b f u v w j k ≠ 0 ∧ (c^2 * (t*(f+b))).im ≠ 0)

variable {c b t a d e f u v w j k : ℂ}

theorem initial_gap (hc : GoodAngle c) (ht : t ≠ 0)
    (h : Eqs 0 t a d e f u v w j k) : Gap c 0 t d f u v w j k := by
  by_cases hz : (c^2*(t*(d*v))).im = 0
  · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hf⟩ := at_zero hc ht h hz
    right
    constructor
    · simp only [minor, det3]
      convert (mul_ne_zero (by norm_num : (8 : ℂ) ≠ 0) (pow_ne_zero 4 hf)) using 2
      ring
    · rw [add_zero]
      apply hc.avoid ht h.eight hf
      rw [show f^2/(f * -f + 0*0) = -1 by
        rw [mul_neg, zero_mul, add_zero, ← sq, div_neg, div_self (pow_ne_zero _ hf)]]
      exact IsAlgebraic.neg isAlgebraic_one
  · exact .inl (by simpa [sep] using hz)

theorem gap_sep {s : ℝ} (hs : s ≠ 0) (h : Eqs s t a d e f u v w j k)
    (hg : Gap c s t d f u v w j k) : sep c s t d f v j k ≠ 0 := by
  rcases hg with h0 | ⟨hm,hn⟩
  · exact h0
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,_,h9⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := cramer (x := a) (y := d) (z := e) hm
    (by linear_combination h9 - f*h5 + f^2*h1 - s*f*h4)
    (by linear_combination h6 - f*h2)
    (by linear_combination h7 - f*h3)
  have hj : j = -f := by linear_combination h4
  subst j
  have hk : k = s*f := by linear_combination h5 - f*h1
  subst k
  have hv : v = 0 := by linear_combination h2
  subst v
  unfold sep
  rw [show c^2 * (t*((0+(s:ℂ)^3+s^2*f)*(0+(s:ℂ)^3+s^2*(-f)+s*(s*f)))) =
      ((s^5 : ℝ) : ℂ) * (c^2 * (t*(f+s))) by push_cast; ring, Complex.mul_im,ofReal_im,ofReal_re,zero_mul,add_zero]
  exact mul_ne_zero (pow_ne_zero _ hs) hn

end FR11.Quintic
