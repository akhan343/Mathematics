module

public import MF31.Row
public import MF31.Four
public import MF31.Examples
import all MF31.Examples

/-!
# Simultaneous scaling and diagonal addition

Each operation on one row separately preserves stability under the P²
hypothesis. Their combination can move an eigenvalue to the imaginary axis.
The principal minor proof below uses the emitter from checks/generate.py.
-/
@[expose] public section
namespace MF31.Examples
open Matrix Spectral
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def rowExample : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, -4, 3, 3;
    16, 2, -4, 29;
    -1, 2, 2, -2;
    27, 3, -7, 49]

def rowExampleSq : Matrix (Fin 4) (Fin 4) ℝ :=
  !![18, -1, 7, 31;
    851, 19, -171, 1535;
    -26, 6, 7, -47;
    1432, 31, -288, 2583]

theorem rowExample_square : rowExample * rowExample = rowExampleSq := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rowExample, rowExampleSq, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem rowExample_cover (s : Finset (Fin 4)) : s = ∅ ∨
    s = {0} ∨
    s = {1} ∨
    s = {2} ∨
    s = {3} ∨
    s = {0,1} ∨
    s = {0,2} ∨
    s = {0,3} ∨
    s = {1,2} ∨
    s = {1,3} ∨
    s = {2,3} ∨
    s = {0,1,2} ∨
    s = {0,1,3} ∨
    s = {0,2,3} ∨
    s = {1,2,3} ∨
    s = {0,1,2,3} := by
  revert s
  decide +kernel

theorem rowExample_both : IsP2 rowExample := by
  unfold IsP2
  rw [rowExample_square]
  suffices ∀ s : Finset (Fin 4), s.Nonempty →
      0 < rowExample.principalMinor s ∧ 0 < rowExampleSq.principalMinor s from
    ⟨fun s hs => (this s hs).1, fun s hs => (this s hs).2⟩
  intro s hs
  rcases rowExample_cover s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp at hs
  · apply two (k := 1) (f := ![0]) (by decide) (by decide)
    simp only [Matrix.det_fin_one]
    simp only [Matrix.submatrix_apply]
    norm_num [rowExample, rowExampleSq]
  · apply two (k := 1) (f := ![1]) (by decide) (by decide)
    simp only [Matrix.det_fin_one]
    simp only [Matrix.submatrix_apply]
    norm_num [rowExample, rowExampleSq]
  · apply two (k := 1) (f := ![2]) (by decide) (by decide)
    simp only [Matrix.det_fin_one]
    simp only [Matrix.submatrix_apply]
    norm_num [rowExample, rowExampleSq]
  · apply two (k := 1) (f := ![3]) (by decide) (by decide)
    simp only [Matrix.det_fin_one]
    simp only [Matrix.submatrix_apply]
    norm_num [rowExample, rowExampleSq]
  · apply two (k := 2) (f := ![0,1]) (by decide) (by decide)
    simp only [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    norm_num [rowExample, rowExampleSq]
  · apply two (k := 2) (f := ![0,2]) (by decide) (by decide)
    simp only [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    norm_num [rowExample, rowExampleSq]
  · apply two (k := 2) (f := ![0,3]) (by decide) (by decide)
    simp only [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    norm_num [rowExample, rowExampleSq]
  · apply two (k := 2) (f := ![1,2]) (by decide) (by decide)
    simp only [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    norm_num [rowExample, rowExampleSq]
  · apply two (k := 2) (f := ![1,3]) (by decide) (by decide)
    simp only [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    norm_num [rowExample, rowExampleSq]
  · apply two (k := 2) (f := ![2,3]) (by decide) (by decide)
    simp only [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply]
    norm_num [rowExample, rowExampleSq]
  · apply two (k := 3) (f := ![0,1,2]) (by decide) (by decide)
    simp only [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply]
    norm_num [rowExample, rowExampleSq]
  · apply two (k := 3) (f := ![0,1,3]) (by decide) (by decide)
    simp only [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply]
    norm_num [rowExample, rowExampleSq]
  · apply two (k := 3) (f := ![0,2,3]) (by decide) (by decide)
    simp only [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply]
    norm_num [rowExample, rowExampleSq]
  · apply two (k := 3) (f := ![1,2,3]) (by decide) (by decide)
    simp only [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply]
    norm_num [rowExample, rowExampleSq]
  · apply two (k := 4) (f := ![0,1,2,3]) (by decide) (by decide)
    simp only [Matrix.det_fin_three, det4]
    simp only [Matrix.submatrix_apply]
    norm_num [rowExample, rowExampleSq]

def changed : Matrix (Fin 4) (Fin 4) ℝ :=
  rowExample.updateRow 3 ((1384/7:ℝ) • rowExample 3 + Pi.single 3 (2850/7))

theorem changed_imaginary :
    -(Complex.I * 2) ∈ spectrum ℂ (changed.map (algebraMap ℝ ℂ)) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
  change (scalar (Fin 4) (-(Complex.I * 2)) - Complex.ofRealHom.mapMatrix changed).det = 0
  rw [scalar_apply, ← smul_one_eq_diagonal, neg_smul, ← neg_add', Matrix.det_neg]
  suffices ((Complex.I * 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
      Complex.ofRealHom.mapMatrix changed).det = 0 by rw [this,mul_zero]
  rw [det4]
  norm_num [Matrix.det_fin_three, Matrix.submatrix_apply, RingHom.mapMatrix_apply,
    changed, rowExample, Matrix.one_apply, Matrix.updateRow_apply, Pi.single_apply]
  apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]

theorem combined_row_failure :
    IsP2 rowExample ∧ Stable rowExample ∧ ¬ Stable changed := by
  refine ⟨rowExample_both, stability_four _ rowExample_both, ?_⟩
  intro h
  have hp := h _ changed_imaginary
  norm_num at hp

end
end MF31.Examples
