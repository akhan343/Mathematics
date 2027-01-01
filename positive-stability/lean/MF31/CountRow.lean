module

public import MF31.CountDelete
public import MF31.Row
import all MF31.Row
import all MF31.Deletion
import all MF31.Spectral

@[expose] public section
namespace MF31
open Matrix Polynomial Spectral Deletion ComplexConjugate
noncomputable section

theorem count_row {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (h : IsP2 A) (i : Fin (n+1)) (t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u)
    (hc : t ≤ 1 ∨ u = 0) :
    Cube.badCount A = Cube.badCount (A.updateRow i (t • A i + Pi.single i u)) := by
  let B := A.submatrix i.succAbove i.succAbove
  have hb : IsP B := restrictP h.1 _ Fin.succAbove_right_injective
  refine count_segment (n := n+1) (Matrix.charpoly_monic _) (Matrix.charpoly_monic _)
    (by simp) (by simp) ?_
  intro r hr y
  rw [eval_shift, eval_shift, Row.evaluation]
  by_cases hy : y = 0
  · rw [hy,Complex.ofReal_zero,mul_zero,mul_zero,zero_add]
    apply separate (d := 1) hr
    · simpa using shift_zero h.1
    · simp only [one_mul,Complex.conj_re,Complex.add_re,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact add_pos_of_pos_of_nonneg (mul_pos ht (shift_zero h.1))
        (mul_nonneg hu (shift_zero hb).le)
  have hp : 0 < (Complex.I * y * (shift B (Complex.I*y)).det *
      conj (shift A (Complex.I*y)).det).re := by
    unfold B
    rw [cofactor_re,diag_cofactor]
    refine mul_pos (sq_pos_of_ne_zero hy) ?_
    simp only [Matrix.submatrix_add, Matrix.submatrix_smul, Pi.add_apply, Pi.smul_apply,
      Matrix.submatrix_one _ Fin.succAbove_right_injective]
    exact shift_pos (restrictP h.2 _ Fin.succAbove_right_injective) _ (sq_pos_of_ne_zero hy)
  rcases hc with hdown|rfl
  · exact separate hr hp (Row.down ht hdown hp)
  · have hq := Row.inner h i y
    refine separate (d := (shift A (Complex.I*y)).det) hr ?_ (Row.up ht hp hq)
    have hn : (shift A (Complex.I*y)).det ≠ 0 := by
      intro he
      simp [he] at hp
    rw [Complex.mul_conj]
    exact Complex.normSq_pos.mpr hn


end
end MF31

#print axioms MF31.count_row
