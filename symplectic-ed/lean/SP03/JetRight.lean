module
public import SP03.JetCritical

/-! The right symplectic equation paired with the original tangent equation. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix
set_option maxHeartbeats 2000000
variable {m : ℕ} {d : Idx m → ℂ} {V : ComplexMat m} {p q a b : ℚ} {U W X Y : Mat m F}

open Retraction CriticalCorrection
def rightEqs {K : Type} [Field K] (U X : Mat m K) :=
  X * std m K * Xᵀ - std m K + (residual U X + (residual U X)ᵀ)

theorem right_zero (h : critical U X) : rightEqs U X = 0 := by
  rw [rightEqs,sp_reverse h.1,sub_self,
    show (residual U X)ᵀ = _ from (polynomial_system.mp h).2,add_neg_cancel,add_zero]

theorem split_right (h : low b (rightEqs U X)) :
    low b (defect Xᵀ) ∧ low b (residual U X + (residual U X)ᵀ) := by
  have e : low b (defect Xᵀ + (residual U X + (residual U X)ᵀ)) := by
    rw [defect,transpose_transpose]
    exact h
  have t := e.tr
  rw [transpose_add,defect_tr,transpose_add,transpose_transpose] at t
  constructor
  · apply low_of_double
    convert e.sub t using 1
    abel
  · apply low_of_double
    convert e.add t using 1
    abel

theorem right_iff : rightEqs U X = 0 ↔ critical U X := by
  refine ⟨fun h => ?_,right_zero⟩
  have a (b : ℚ) := split_right (show low b (rightEqs U X) by rw [h]; exact low_zero _)
  have z {A : Mat m F} (k : ∀ b, low b A) : A = 0 := by
    apply part_ext
    intro r
    rw [low_iff.mp (k (r+1)) _ (by linarith),part_zero]
  have t : Sp Xᵀ := sub_eq_zero.mp (z (fun b => (a b).1))
  refine polynomial_system.mpr ⟨?_,eq_neg_of_add_eq_zero_right (z fun b => (a b).2)⟩
  simpa only [Sp,transpose_transpose] using sp_reverse t

theorem right_approx (hx : low q X) (hu : low q U) (e : low b (rightEqs U X)) :
    ∃ S, skew S ∧ low (q+b) (X + std m F * X * S - U) := by
  obtain ⟨p,h⟩ := split_right e
  let H := ((2:F)⁻¹) • (residual U X + (residual U X)ᵀ)
  have t : Hᵀ=H := by
    rw [show H = ((2:F)⁻¹) • _ from rfl,transpose_smul,transpose_add,transpose_transpose,add_comm]
  have dbl : H+H=residual U X + (residual U X)ᵀ := twice _
  have k : low b H := low_of_double (by rw [dbl]; exact h)
  refine ⟨(residual U X)ᵀ-H,?_,?_⟩
  · rw [skew,transpose_sub,transpose_transpose,t]
    linear_combination (norm := abel) -dbl
  have i : X + std m F * X * ((residual U X)ᵀ-H) - U =
      -(std m F * defect Xᵀ * (U-X)) - std m F * X * H := by
    rw [residual,transpose_mul,transpose_mul,transpose_transpose,std_transpose,
      Matrix.mul_sub,Matrix.neg_mul,Matrix.mul_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_assoc (std m F) X (std m F),
      Matrix.mul_assoc (std m F) _ Xᵀ,defect,transpose_transpose,
      Matrix.mul_sub (std m F),std_square,Matrix.sub_mul,Matrix.neg_mul,Matrix.one_mul]
    abel
  rw [i]
  exact (((jlow.left p).mul (hu.sub hx)).neg.mono (by linarith)).sub ((jlow.left hx).mul k)

#print axioms right_iff
#print axioms right_approx

end SP03.Series.Jet
end
