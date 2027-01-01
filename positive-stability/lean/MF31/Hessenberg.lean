module
public import MF31.Small
public import MF31.Deletion
import all MF31.Deletion
import all MF31.Spectral

/-! Deleting just after every prefix. The square condition used at one
step only involves the previous prefix, so a one-sided zero pattern
propagates exactly the part of the square needed at the next step. -/
@[expose] public section
namespace MF31
open Spectral Deletion Polynomial FOWTCert Matrix
noncomputable section
variable {n : ℕ}

/-- It suffices to check the restriction of the full square to the indices
other than i, even if the full square is not P. -/
theorem stable_iff_delete_local {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (h : IsP A) (i : Fin (n+1))
    (hs : IsP ((A*A).submatrix i.succAbove i.succAbove)) :
    Stable A ↔ Stable (A.submatrix i.succAbove i.succAbove) := by
  let B := A.submatrix i.succAbove i.succAbove
  let q := (-B).charpoly
  have hB : IsP B := by
    let g : Fin n ↪ Fin (n+1) := ⟨i.succAbove, Fin.succAbove_right_injective⟩
    intro s hs
    change 0 < (A.submatrix g g).principalMinor s
    rw [principalMinor_submatrix]
    exact h _ hs.map
  have hm : q.Monic := (-B).charpoly_monic
  have heq : IsHurwitz ((X + C (1 : ℝ)) * q) ↔ IsHurwitz q := by
    rw [isHurwitz_mul_iff, and_iff_right linear]
  rw [stable_iff, stable_iff]
  change IsHurwitz (-A).charpoly ↔ IsHurwitz q
  rw [← heq]
  refine segment (n := n+1) (-A).charpoly_monic ((monic_X_add_C _).mul hm)
    (by simp) ?_ ?_
  · rw [natDegree_mul (X_add_C_ne_zero _) hm.ne_zero, natDegree_X_add_C]
    simp [q, Nat.add_comm]
  intro t ht y
  unfold q
  rw [map_mul, map_add, aeval_X, aeval_C, map_one, eval_shift, eval_shift]
  by_cases hy : y = 0
  · rw [hy, Complex.ofReal_zero, mul_zero, zero_add, one_mul]
    apply separate (d := 1) ht
    · simpa using shift_zero h
    · simpa using shift_zero hB
  apply axis_test ht hy
  rw [cofactor_re, diag_cofactor]
  refine mul_pos (sq_pos_of_ne_zero hy) ?_
  simp only [Matrix.submatrix_add, Matrix.submatrix_smul, Pi.add_apply, Pi.smul_apply,
    Matrix.submatrix_one _ Fin.succAbove_right_injective]
  exact shift_pos hs _ (sq_pos_of_ne_zero hy)

/-- For each k, entries more than one step back vanish either in
row k or in column k. The choice may depend on k. -/
def Stair (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j k : Fin n, i.val + 1 < k.val → j.val + 1 < k.val → A i k * A k j = 0

theorem stable_stair_aux (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (h : IsP A) (hs : IsP ((A*A).submatrix Fin.castSucc Fin.castSucc))
    (hz : Stair A) : Stable A := by
  induction n with
  | zero =>
    rw [← Fin.succAbove_last] at hs
    apply (stable_iff_delete_local A h _ hs).mpr
    by_contra bad
    obtain ⟨z, _, he⟩ := bad_root bad
    rw [Matrix.det_isEmpty] at he
    exact one_ne_zero he
  | succ m ih =>
    have ht := stable_iff_delete_local A h (Fin.last (m+1))
    rw [Fin.succAbove_last] at ht
    apply (ht hs).mpr
    let B := A.submatrix Fin.castSucc Fin.castSucc
    apply ih B (restrictP h _ (Fin.castSucc_injective _))
    · have e : (B*B).submatrix Fin.castSucc Fin.castSucc =
          ((A*A).submatrix Fin.castSucc Fin.castSucc).submatrix Fin.castSucc Fin.castSucc := by
        ext i j
        simp only [Matrix.submatrix_apply, Matrix.mul_apply]
        rw [Fin.sum_univ_castSucc (n := m+1)]
        rw [hz _ _ _ (by simp) (by simp), add_zero]
        rfl
      rw [e]
      exact restrictP hs _ (Fin.castSucc_injective _)
    · intro i j k hi hj
      exact hz i.castSucc j.castSucc k.castSucc hi hj

theorem stable_stair (A : Matrix (Fin n) (Fin n) ℝ) (h : IsP2 A) (hz : Stair A) :
    Stable A := by
  cases n with
  | zero => exact small 0 (by decide) A h
  | succ m => exact stable_stair_aux A h.1 (restrictP h.2 _ (Fin.castSucc_injective _)) hz

theorem stable_hessenberg (A : Matrix (Fin n) (Fin n) ℝ) (h : IsP2 A)
    (hz : ∀ i j, j.val + 1 < i.val → A i j = 0) : Stable A := by
  apply stable_stair A h
  intro i j k _ hj
  rw [hz k j hj, mul_zero]

end
end MF31
