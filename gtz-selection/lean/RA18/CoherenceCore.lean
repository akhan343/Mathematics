module
public import RA18.Dual
@[expose] public section
/-! Selecting three rows from five separated real directions. -/
open Matrix Finset
noncomputable section
namespace RA18
namespace Coherence

def cap : ℝ := Real.sqrt 3 / 3

/-- For a Gram matrix with unit diagonal, the shifted determinant
equals two thirds times the difference of 4/9 and this expression. -/
def defect (a b c : ℝ) := a^2 + b^2 + c^2 - 3*a*b*c

variable (u : Fin 5 → Fin 3 → ℝ)

lemma welch (hu : ∀ i, u i ⬝ᵥ u i = 1) :
    25/3 ≤ ∑ i, ∑ j, (u i ⬝ᵥ u j)^2 := by
  let A := Matrix.of u
  let H := Aᵀ * A
  have Hsym (i j) : H i j = H j i := by
    simp [H,Matrix.mul_apply,mul_comm]
  have ht : H.trace = 5 := by
    rw [show H = Aᵀ * A from rfl,trace_mul_comm]
    have he (i) : (A * Aᵀ) i i = 1 := hu i
    simp [Matrix.trace,he]
  have he : (H * H).trace = ∑ i, ∑ j, (u i ⬝ᵥ u j)^2 := by
    have hh : (H * H).trace = ((A * Aᵀ) * (A * Aᵀ)).trace := by
      unfold H
      rw [Matrix.mul_assoc,trace_mul_comm Aᵀ]
      simp only [Matrix.mul_assoc]
    rw [hh, trace]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply,Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    change (u i ⬝ᵥ u j) * (u j ⬝ᵥ u i) = _
    rw [dotProduct_comm (u j),sq]
  rw [← he]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 3 => (1:ℝ)) (fun i => H i i)
  have htr : ∑ i, H i i = 5 := ht
  simp [htr] at hcs
  have hle : ∑ i, (H i i)^2 ≤ (H * H).trace := by
    refine sum_le_sum fun i _ => ?_
    rw [diag_apply,Matrix.mul_apply]
    have hh : ∀ j ∈ univ, 0 ≤ H i j * H j i := fun j _ => by
      rw [Hsym i j]; exact mul_self_nonneg _
    rw [sq]
    exact single_le_sum hh (mem_univ _)
  linarith only [hle,hcs]

lemma pair_sum : 0 ≤ ∑ i, ∑ j, u i ⬝ᵥ u j := by
  have h : (∑ i, u i) ⬝ᵥ (∑ i, u i) = ∑ i, ∑ j, u i ⬝ᵥ u j := by
    rw [sum_dotProduct]
    exact sum_congr rfl fun i _ => dotProduct_sum _ _ _
  rw [← h]
  exact self_nn _


end Coherence
end RA18
