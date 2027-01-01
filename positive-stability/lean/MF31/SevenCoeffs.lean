module
public import MF31.SevenCriterion
public import MF31.SevenRatio
import all MF31.SevenRatio
import all MF31.Spectral

/-! The three leading nontrivial coefficients of the squared spectrum. -/

@[expose] public section
namespace MF31.Conditional
set_option maxRecDepth 4096
open Polynomial Matrix Ratio
noncomputable section

private def even7 (a b c d e f g : ℝ) : ℝ[X] :=
  X^14 + C a * X^12 + C b * X^10 + C c * X^8 + C d * X^6 +
    C e * X^4 + C f * X^2 + C g

private theorem square_poly (A : Matrix (Fin 7) (Fin 7) ℝ) :
    let a := minors A 1
    let b := minors A 2
    let c := minors A 3
    let d := minors A 4
    let e := minors A 5
    let f := minors A 6
    let g := minors A 7
    let q := (-(A*A)).charpoly.coeff
    even7 (q 6) (q 5) (q 4) (q 3) (q 2) (q 1) (q 0) =
      even7 (a^2-2*b) (b^2+2*d-2*a*c) (c^2+2*a*e-2*b*d-2*f)
        (d^2-2*c*e+2*b*f-2*a*g) (e^2-2*d*f+2*c*g) (f^2-2*e*g) (g^2) := by
  dsimp only
  rw [first_minor A]
  apply Polynomial.funext
  intro x
  have hm := (-(A*A)).charpoly_monic.coeff_natDegree
  rw [charpoly_natDegree_eq_dim,Fintype.card_fin] at hm
  have hz := Ratio.norm_sq A x
  rw [(av A x).1,(av A x).2,eval_eq_sum_range,charpoly_natDegree_eq_dim,Fintype.card_fin] at hz
  simp only [P,Q] at hz
  norm_num [even7, Finset.sum_range_succ,hm] at hz ⊢
  linear_combination -hz

theorem square_bounds (A : Matrix (Fin 7) (Fin 7) ℝ) (hp : IsP2 A) :
    let a := minors A 1
    let b := minors A 2
    let c := minors A 3
    let d := minors A 4
    let e := minors A 5
    let f := minors A 6
    2*b < a^2 ∧ 2*a*c < b^2+2*d ∧ 2*b*d+2*f < c^2+2*a*e := by
  dsimp only
  have hh := square_poly A
  have h1 := congrArg (fun p : ℝ[X] => p.coeff 12) hh
  have h2 := congrArg (fun p : ℝ[X] => p.coeff 10) hh
  have h3 := congrArg (fun p : ℝ[X] => p.coeff 8) hh
  simp only [even7,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow] at h1 h2 h3
  norm_num at h1 h2 h3
  refine ⟨?_,?_,?_⟩
  · linarith only [h1,Spectral.coeff_pos hp.2 6 (by decide)]
  · linarith only [h2,Spectral.coeff_pos hp.2 5 (by decide)]
  · linarith only [h3,Spectral.coeff_pos hp.2 4 (by decide)]

end
end MF31.Conditional
#print axioms MF31.Conditional.square_bounds
