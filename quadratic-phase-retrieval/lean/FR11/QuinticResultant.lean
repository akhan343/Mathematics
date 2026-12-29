module
public import FR11.QuinticAngle

/-!
# The twisted product on complex quintics
-/

@[expose] public section
noncomputable section
namespace FR11.Quintic

open Complex Polynomial
open scoped ComplexConjugate

set_option maxHeartbeats 3000000

def Y3 (p q : ℂ) := 2*p-q-2
def Y4 (p q r : ℂ) := p^2 - 4*p + 2*q-r+2
def Y5 (p q r : ℂ) := -(3*p^2)+2*p*q+6*p-4*q+2*r-2

macro "alg_num" : tactic =>
  `(tactic| repeat' first | assumption | apply IsAlgebraic.add | apply IsAlgebraic.sub |
    apply IsAlgebraic.inv | apply IsAlgebraic.mul | apply IsAlgebraic.neg | apply IsAlgebraic.pow | apply alg_div |
    exact isAlgebraic_one | exact isAlgebraic_zero | apply alg_int)

theorem case3 (p q r : ℂ)
    (h6 : Y5 p q r + p*Y4 p q r + q*Y3 p q + r*(2-p) = 0)
    (h7 : p*Y5 p q r + q*Y4 p q r + r*Y3 p q = 0)
    (hr : r = 0) :
    p ≠ 0 ∧ 2-p ≠ 0 ∧ Alg p ∧ Alg q ∧ Alg r := by
  subst r
  unfold Y3 Y4 Y5 at h6 h7
  have hA : -q^2 + (6*p-6)*q + (p^3-7*p^2+8*p-2) = 0 := by
    linear_combination h6
  have hC : (3*p^2+4*p-10)*q + (-p^3-8*p^2+14*p-4) = 0 := by
    linear_combination h7 + 2*h6
  have hP : 9*p^7-22*p^6-6*p^5+78*p^4-148*p^3+168*p^2-104*p+24 = 0 := by
    linear_combination (3*p^2+4*p-10)^2 * hA +
      ((3*p^2+4*p-10)*q - (3*p^2+4*p-10)*(6*p-6) - (-p^3-8*p^2+14*p-4))*hC
  have hp : Alg p := by
    let f : ℚ[X] := 9*X^7-22*X^6-6*X^5+78*X^4-148*X^3+168*X^2-104*X+24
    refine ⟨f, fun he => ?_, ?_⟩
    · have hh := congrArg (eval (0 : ℚ)) he
      norm_num [f] at hh
    · simpa [f, map_ofNat] using hP
  have hq := alg_quadratic (q := q) (J := 6*p-6) (K := p^3-7*p^2+8*p-2)
    (by alg_num) (by alg_num) hA
  refine ⟨?_, ?_, hp, hq, ?_⟩
  · intro hz
    norm_num [hz] at hP
  · intro hz
    have he := (sub_eq_zero.mp hz).symm
    norm_num [he] at hP
  · exact isAlgebraic_zero

theorem case4 (p q r : ℂ)
    (h6 : Y5 p q r + p*Y4 p q r + q*Y3 p q + r*(2-p) = 0)
    (h7 : p*Y5 p q r + q*Y4 p q r + r*Y3 p q = 0)
    (h5 : Y5 p q r = 0) :
    p ≠ 0 ∧ 2-p ≠ 0 ∧ Alg p ∧ Alg q ∧ Alg r := by
  unfold Y5 at h5
  unfold Y3 Y4 Y5 at h6 h7
  have hA : -q^2 + (2*p^2-2*p+2)*q + (-(2*p^3)+5*p^2-6*p+2) = 0 := by
    linear_combination h6 - (2-p)*h5
  have hC : (4*p^3-12*p^2+16*p-8)*q + (-(4*p^4)+17*p^3-31*p^2+24*p-6) = 0 := by
    linear_combination h7 - (2*p-1-q)*h5 + (2*p-2)*hA
  have hP : -(8*p^8)+64*p^7-233*p^6+502*p^5-681*p^4+572*p^3-276*p^2+64*p-4 = 0 := by
    linear_combination (4*p^3-12*p^2+16*p-8)^2 * hA +
      ((4*p^3-12*p^2+16*p-8)*q - (4*p^3-12*p^2+16*p-8)*(2*p^2-2*p+2) - (-(4*p^4)+17*p^3-31*p^2+24*p-6))*hC
  have hp : Alg p := by
    let f : ℚ[X] := -(8*X^8)+64*X^7-233*X^6+502*X^5-681*X^4+572*X^3-276*X^2+64*X-4
    refine ⟨f, fun he => ?_, ?_⟩
    · have hh := congrArg (eval (0 : ℚ)) he
      norm_num [f] at hh
    · simpa [f, map_ofNat] using hP
  have hq := alg_quadratic (q := q) (J := 2*p^2-2*p+2) (K := -(2*p^3)+5*p^2-6*p+2)
    (by alg_num) (by alg_num) hA
  refine ⟨?_, ?_, hp, hq, ?_⟩
  · intro hz
    norm_num [hz] at hP
  · intro hz
    have he := (sub_eq_zero.mp hz).symm
    norm_num [he] at hP
  · rw [show r = (3*p^2-2*p*q-6*p+4*q+2)/2 by linear_combination h5/2]
    alg_num

end FR11.Quintic
