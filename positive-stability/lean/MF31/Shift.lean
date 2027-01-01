module

public import MF31.Examples
import all MF31.Examples

/-! Two interpolations that can lose strict positivity in order four.
The same trailing pair witnesses failure for both interpolations. -/
@[expose] public section

namespace MF31.Examples
open Matrix
noncomputable section

def shiftExample : Matrix (Fin 4) (Fin 4) ℝ :=
  !![10,3,0,1; 0,3,3,1; -3,0,1,0; -2,2,-3,1]

def shiftExampleSq : Matrix (Fin 4) (Fin 4) ℝ :=
  !![98,41,6,14; -11,11,9,4; -33,-9,1,-3; -13,2,0,1]

theorem shiftExample_square : shiftExample * shiftExample = shiftExampleSq := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [shiftExample, shiftExampleSq, Matrix.mul_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem shiftExample_both : IsP2 shiftExample := by
  unfold IsP2
  rw [shiftExample_square]
  suffices ∀ s : Finset (Fin 4), s.Nonempty →
      0 < shiftExample.principalMinor s ∧ 0 < shiftExampleSq.principalMinor s from
    ⟨fun s hs => (this s hs).1, fun s hs => (this s hs).2⟩
  intro s hs
  rcases four_cover s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp at hs
  all_goals first
    | apply two (f := ![0]) (by decide) (by decide)
    | apply two (f := ![1]) (by decide) (by decide)
    | apply two (f := ![2]) (by decide) (by decide)
    | apply two (f := ![3]) (by decide) (by decide)
    | apply two (f := ![0,1]) (by decide) (by decide)
    | apply two (f := ![0,2]) (by decide) (by decide)
    | apply two (f := ![0,3]) (by decide) (by decide)
    | apply two (f := ![1,2]) (by decide) (by decide)
    | apply two (f := ![1,3]) (by decide) (by decide)
    | apply two (f := ![2,3]) (by decide) (by decide)
    | apply two (f := ![0,1,2]) (by decide) (by decide)
    | apply two (f := ![0,1,3]) (by decide) (by decide)
    | apply two (f := ![0,2,3]) (by decide) (by decide)
    | apply two (f := ![1,2,3]) (by decide) (by decide)
    | apply two (f := ![0,1,2,3]) (by decide) (by decide)
  all_goals
    simp only [Matrix.det_fin_one, Matrix.det_fin_two, Matrix.det_fin_three, det4,
      Matrix.submatrix_apply]
    norm_num [shiftExample, shiftExampleSq]

private theorem lastPair (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.principalMinor {2,3} = A 2 2 * A 3 3 - A 2 3 * A 3 2 := by
  let e : Fin 2 ↪ Fin 4 := ⟨![2,3], by decide⟩
  let g : (Finset.univ : Finset (Fin 2)) ≃ Fin 2 :=
    ⟨Subtype.val, fun i => ⟨i,Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  rw [show ({2,3} : Finset (Fin 4)) = Finset.univ.map e from by decide,
    ← Matrix.principalMinor_submatrix, Matrix.principalMinor_def]
  change ((A.submatrix e e).submatrix g g).det = _
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fin_two]
  rfl

theorem shiftExample_pair :
    ((shiftExample + 1) * (shiftExample + 1)).principalMinor {2,3} = -2 ∧
    (shiftExample * shiftExample + shiftExample).principalMinor {2,3} = -5 := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    shiftExample_square, lastPair, lastPair]
  norm_num [shiftExample, shiftExampleSq, Matrix.one_apply]

theorem failure_shift : IsP2 shiftExample ∧
    ¬ IsP ((shiftExample + 1) * (shiftExample + 1)) ∧
    ¬ IsP (shiftExample * shiftExample + shiftExample) := by
  refine ⟨shiftExample_both, ?_, ?_⟩
  · intro h
    have h' := h {2,3} (by decide)
    rw [shiftExample_pair.1] at h'
    norm_num at h'
  · intro h
    have h' := h {2,3} (by decide)
    rw [shiftExample_pair.2] at h'
    norm_num at h'

end
end MF31.Examples
