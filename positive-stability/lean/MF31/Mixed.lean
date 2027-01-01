module

public import MF31.Median
import all MF31.Examples

/-! An order-three obstruction to a resolvent criterion for positive stability. -/
@[expose] public section
namespace MF31.Examples
open Matrix
noncomputable section
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ

def mixed : Mat :=
  !![20, -4, -1;
     -4,  1, -5;
    -15,  3,  1]

def mixedSq : Mat :=
  !![431, -87, -1;
      -9,   2, -6;
    -327,  66,  1]

theorem mixed_square : mixed * mixed = mixedSq := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mixed, mixedSq, mul_apply, Fin.sum_univ_three]

private theorem cover3 (s : Finset (Fin 3)) :
    s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {2} ∨
    s = {0,1} ∨ s = {0,2} ∨ s = {1,2} ∨ s = {0,1,2} := by
  revert s
  decide +kernel

set_option maxHeartbeats 1500000

theorem mixed_both : IsP2 mixed := by
  unfold IsP2
  rw [mixed_square]
  suffices ∀ s : Finset (Fin 3), s.Nonempty →
      0 < mixed.principalMinor s ∧ 0 < mixedSq.principalMinor s from
    ⟨fun s hs => (this s hs).1, fun s hs => (this s hs).2⟩
  intro s hs
  rcases cover3 s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp at hs
  all_goals first
    | apply two (f := ![0]) (by decide) (by decide)
    | apply two (f := ![1]) (by decide) (by decide)
    | apply two (f := ![2]) (by decide) (by decide)
    | apply two (f := ![0,1]) (by decide) (by decide)
    | apply two (f := ![0,2]) (by decide) (by decide)
    | apply two (f := ![1,2]) (by decide) (by decide)
    | apply two (f := ![0,1,2]) (by decide) (by decide)
  all_goals
    simp only [det_fin_one, det_fin_two, det_fin_three, submatrix_apply]
    norm_num [mixed, mixedSq]

def resolvent (A : Mat) (t : ℝ) : Mat :=
  (A + t • (1 : Mat)) * (A*A + (t^2) • (1 : Mat))⁻¹

theorem mixed_entry : resolvent mixed 2 0 0 = -8/3111 := by
  let C : Mat := !![142/3111, 41/1037, 176/3111;
                     223/1037, 616/3111, 291/1037;
                     152/1037, -29/1037, 203/1037]
  have hc : (mixedSq + ((2:ℝ)^2) • (1 : Mat)) * C = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [mixedSq, C, Matrix.one_apply]
  unfold resolvent
  rw [mixed_square, inv_eq_right_inv hc, Matrix.mul_apply, Fin.sum_univ_three]
  norm_num [C, mixed, Matrix.one_apply]

theorem mixed_rows :
    ((mixed*mixed + ((2:ℝ)^2) • (1 : Mat)).updateRow 0
      ((mixed + (2:ℝ) • (1 : Mat)) 0)).det = -24 := by
  rw [mixed_square, det_fin_three]
  norm_num [mixed, mixedSq, updateRow_apply, Matrix.one_apply]

theorem failure_mixed : IsP2 mixed ∧ ¬ IsP (resolvent mixed 2) := by
  refine ⟨mixed_both, ?_⟩
  intro h
  have hv : (![1,0,0] : Fin 3 → ℝ) ≠ 0 := fun e => by
    have := congrFun e 0
    norm_num at this
  obtain ⟨i,hi⟩ := h.sign _ hv
  fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_three, mixed_entry] at hi

end
end MF31.Examples

#print axioms MF31.Examples.failure_mixed
