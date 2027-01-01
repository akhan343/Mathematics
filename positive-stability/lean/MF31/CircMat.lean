module

public import MF31.CircBase
public import Mathlib.LinearAlgebra.Matrix.Circulant
import all MF31.FiveGap
import MF31.Examples

/-! Identify the polynomial coordinates with principal minors and characteristic
coefficients of the circulant and its ordinary square. -/
@[expose] public section
namespace MF31.Circ
noncomputable section
open Matrix Five

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def mat (a b c d e : ℝ) : M :=
  !![a,e,d,c,b;
     b,a,e,d,c;
     c,b,a,e,d;
     d,c,b,a,e;
     e,d,c,b,a]

theorem mat_eq (f : Fin 5 → ℝ) :
    circulant f = mat (f 0) (f 1) (f 2) (f 3) (f 4) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem det_pos {A : M} (h : IsP A) {n : ℕ} [NeZero n]
    (f : Fin n → Fin 5) (hf : Function.Injective f) : 0 < (A.submatrix f f).det := by
  have hp := h _ (Finset.univ_nonempty.map (f := (⟨f,hf⟩ : Fin n ↪ Fin 5)))
  rw [← Matrix.principalMinor_submatrix, Matrix.principalMinor_def] at hp
  let g : (Finset.univ : Finset (Fin n)) ≃ Fin n :=
    ⟨Subtype.val, fun i => ⟨i,Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Matrix.det_submatrix_equiv_self g (A.submatrix f f)]
  exact hp

theorem det_mat (a b c d e : ℝ) : (mat a b c d e).det = mh a b c d e := by
  simp [Examples.det5, Examples.det4, det_fin_three, mat, mh]
  ring

theorem minor_pos (a b c d e : ℝ) (h : IsP (mat a b c d e)) :
    0 < a ∧ 0 < mp a b c d e ∧ 0 < mq a b c d e ∧
    0 < mD a b c d e ∧ 0 < mE a b c d e ∧ 0 < mg a b c d e ∧ 0 < mh a b c d e := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact det_pos h ![0] (by decide)
       |>.trans_eq (by rw [Matrix.det_fin_one]; rfl)
  · refine (det_pos h ![0,1] (by decide)).trans_eq ?_
    rw [det_fin_two]
    simp [mat, mp]; ring
  · refine (det_pos h ![0,2] (by decide)).trans_eq ?_
    rw [det_fin_two]
    simp [mat, mq]; ring
  · refine (det_pos h ![0,1,2] (by decide)).trans_eq ?_
    rw [det_fin_three]
    simp [mat, mD]; ring
  · refine (det_pos h ![0,2,4] (by decide)).trans_eq ?_
    rw [det_fin_three]
    simp [mat, mE]; ring
  · refine (det_pos h ![0,1,2,3] (by decide)).trans_eq ?_
    rw [Examples.det4]
    simp only [det_fin_three, Matrix.submatrix_apply]
    simp [mat, mg]; ring
  · rw [← det_mat]
    exact det_pos h id (by exact Function.injective_id)

theorem square_mat (a b c d e : ℝ) :
    mat a b c d e * mat a b c d e =
      mat (mr a b c d e) (mb a b c d e) (mc a b c d e) (md a b c d e) (me a b c d e) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mat, Matrix.mul_apply, Fin.sum_univ_succ, mr, mb, mc, md, me] <;> ring

private theorem shift (a b c d e x : ℝ) :
    x • (1 : M) + mat a b c d e = mat (x+a) b c d e := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

theorem coeff_mat (a b c d e : ℝ) :
    coef (mat a b c d e) 1 = 5*a ∧
    coef (mat a b c d e) 2 = 5*(mp a b c d e + mq a b c d e) ∧
    coef (mat a b c d e) 3 = 5*(mD a b c d e + mE a b c d e) ∧
    coef (mat a b c d e) 4 = 5*mg a b c d e := by
  have H (x : ℝ) :
      x^5 + 5*a*x^4 + 5*(mp a b c d e + mq a b c d e)*x^3 +
        5*(mD a b c d e + mE a b c d e)*x^2 + 5*mg a b c d e*x + mh a b c d e =
      x^5 + coef (mat a b c d e) 1*x^4 + coef (mat a b c d e) 2*x^3 +
        coef (mat a b c d e) 3*x^2 + coef (mat a b c d e) 4*x + coef (mat a b c d e) 5 := by
    rw [← Five.real_eval, shift, det_mat]
    unfold mp mq mD mE mg mh
    ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [H 0, H 1, H (-1), H 2, H (-2)]

end
end MF31.Circ
