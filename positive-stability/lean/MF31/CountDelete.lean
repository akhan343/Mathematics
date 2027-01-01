module

public import MF31.CountPath
public import MF31.Mixtures
import all MF31.Deletion

@[expose] public section
namespace MF31
open Matrix Polynomial FOWTCert Spectral Deletion ComplexConjugate
noncomputable section
variable {n : ℕ}
theorem count_mix (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (h : IsP2 A)
    (w : Fin (n+1) → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    Cube.badCount A = countRight (mix A w) := by
  have positive (f : Fin (n+1) → ℝ) (hf : ∀ i, 0 < f i) :
      0 < ∑ i, w i * f i := by
    have t : ∃ i, 0 < w i := by
      by_contra! h0
      have w0 : ∀ i, w i = 0 := fun i => le_antisymm (h0 i) (hw i)
      simp [w0] at hs
    obtain ⟨i,hi⟩ := t
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (hf j).le)
      ⟨i, Finset.mem_univ i, mul_pos hi (hf i)⟩
  have hdeg : (mix A w).natDegree ≤ n := by
    unfold mix
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have hc : (mix A w).coeff n = 1 := by
    unfold mix
    rw [finsetSum_coeff, ← hs]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_C_mul]
    have hm := (-(A.submatrix i.succAbove i.succAbove)).charpoly_monic.coeff_natDegree
    simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hm
    rw [hm, mul_one]
  have hm := monic_of_natDegree_le_of_coeff_eq_one n hdeg hc
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rw [hc]; exact one_ne_zero)
  change countRight (-A).charpoly = countRight (mix A w)
  rw [← count_linear _ hm]
  refine count_segment (n := n+1) (-A).charpoly_monic ((monic_X_add_C _).mul hm)
    (by simp) ?_ ?_
  · rw [natDegree_mul (X_add_C_ne_zero _) hm.ne_zero, natDegree_X_add_C, hd, Nat.add_comm]
  intro t ht y
  rw [map_mul, map_add, aeval_X, aeval_C, map_one, eval_shift]
  unfold mix
  rw [map_sum]
  simp only [map_mul, aeval_C, Complex.coe_algebraMap, eval_shift]
  by_cases hy : y = 0
  · rw [hy, Complex.ofReal_zero, mul_zero, zero_add, one_mul]
    apply separate (d := 1) ht
    · simpa using shift_zero h.1
    rw [one_mul, Complex.conj_re, Complex.re_sum]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    apply positive
    intro i
    apply shift_zero
    let g : Fin n ↪ Fin (n+1) := ⟨i.succAbove, Fin.succAbove_right_injective⟩
    intro s hne
    change 0 < (A.submatrix g g).principalMinor s
    rw [principalMinor_submatrix]
    exact h.1 _ hne.map
  apply axis_test ht hy
  rw [Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
  simp_rw [show ∀ (x y z : ℂ) (c : ℝ), (x * (↑c * y) * z).re = c * (x*y*z).re by
    intro x y z c
    rw [show x * (↑c * y) * z = ↑c * (x*y*z) by ring]
    simp]
  apply positive
  intro i
  have hpos := cofactor_pos h.2 i |y| (abs_pos.mpr hy)
  rw [cofactor_re, sq_abs] at hpos
  exact (cofactor_re A i y).symm ▸ hpos

theorem count_delete (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (h : IsP2 A)
    (i : Fin (n+1)) :
    Cube.badCount A = Cube.badCount (A.submatrix i.succAbove i.succAbove) := by
  have hh := count_mix A h (fun j => if j = i then 1 else 0)
    (by intro j; split <;> norm_num) (by simp)
  simpa [mix,ite_mul, Cube.badCount,countRight] using hh

end
end MF31

#print axioms MF31.count_delete
#print axioms MF31.count_mix
