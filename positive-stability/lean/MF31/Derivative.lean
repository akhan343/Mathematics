module
public import MF31.CountDelete

@[expose] public section
namespace MF31
open Matrix Polynomial Deletion
variable {n : ℕ}
noncomputable section

theorem derivative_charpoly (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    derivative A.charpoly = ∑ i : Fin (n+1), (A.submatrix i.succAbove i.succAbove).charpoly := by
  let B (i : Fin (n+1)) := Matrix.of fun j k => if k = i then
    derivative (A.charmatrix j k) else A.charmatrix j k
  have eq (i : Fin (n+1)) : (B i).det = (A.submatrix i.succAbove i.succAbove).charpoly := by
    have sub : (B i).submatrix i.succAbove i.succAbove = (A.submatrix i.succAbove i.succAbove).charmatrix := by
      ext j k
      simp [B,Fin.succAbove_ne,Matrix.charmatrix_apply,Matrix.diagonal_apply,
        Fin.succAbove_right_injective.eq_iff]
    rw [det_succ_column _ i,Finset.sum_eq_single i]
    · rw [sub, ← two_mul, pow_mul, show (-1 : ℝ[X]) ^ 2 = 1 by ring]
      simp [B,charpoly]
    · intro j _ hj
      simp [B,Matrix.charmatrix_apply,Matrix.diagonal_apply,hj]
    · simp
  simp_rw [← eq]
  conv_lhs => rw [charpoly,det_apply']
  simp only [map_sum,derivative_mul,derivative_prod_finset,derivative_intCast,zero_mul,zero_add,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [B,of_apply,ite_true]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]

theorem count_derivative (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (h : IsP2 A) :
    Cube.badCount A = countRight (derivative (-A).charpoly) := by
  let u : ℝ := ((n:ℝ)+1)⁻¹
  have hu : 0 < u := by unfold u; positivity
  have hw : ∑ _ : Fin (n+1), u = 1 := by
    simp [u]; exact mul_inv_cancel₀ (by positivity)
  have he : mix A (fun _ => u) = C u * derivative (-A).charpoly := by
    simp only [mix,derivative_charpoly,Finset.mul_sum]
    rfl
  rw [count_mix A h _ (fun _ => hu.le) hw,he]
  simp only [countRight,Polynomial.map_mul,Polynomial.map_C,roots_C_mul _
    (show algebraMap ℝ ℂ u ≠ 0 by simpa using hu.ne')]

end
end MF31

#print axioms MF31.count_derivative
