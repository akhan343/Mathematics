import KE01.Base

noncomputable section
open Matrix Finset
namespace KE01
variable {n : ℕ}

theorem sv_nn (A : Mat n) (i : ℕ) : 0 ≤ sv A i :=
  (toEuclideanLin A).singularValues_nonneg i

theorem sv_mono (A : Mat n) : Antitone (sv A) :=
  (toEuclideanLin A).singularValues_antitone

theorem ortho_t (U : unitaryGroup (Fin n) ℝ) :
    (U : Mat n)ᵀ * (U : Mat n) = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.star_mul_self_of_mem U.property

theorem ortho (U : unitaryGroup (Fin n) ℝ) :
    (U : Mat n) * (U : Mat n)ᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.mul_star_self_of_mem U.property

theorem unit_len (U : unitaryGroup (Fin n) ℝ) (i : Fin n) :
    len2 ((U : Mat n) i) = 1 := by
  change ((U : Mat n) * (U : Mat n)ᵀ) i i = _
  rw [ortho, one_apply_eq]

theorem orth_len {U : Mat n} (h : Uᵀ * U = 1) (x : Vec n) :
    len2 (U *ᵥ x) = len2 x := by
  unfold len2
  rw [dotProduct_mulVec, vecMul_mulVec, h, vecMul_one]

theorem coord_svd (A : Mat n) :
    ∃ U V : unitaryGroup (Fin n) ℝ,
      A = (U : Mat n) * diagonal (fun i : Fin n => sv A i) * (V : Mat n) := by
  simpa [sv] using exists_unitary_mul_diagonal_mul_unitary A

theorem min_bound (A : Mat n) (x : Vec n) :
    sv A (n-1) ^ 2 * len2 x ≤ len2 (A *ᵥ x) := by
  obtain ⟨U,V,h⟩ := coord_svd A
  conv_rhs => rw [h, ← mulVec_mulVec, ← mulVec_mulVec, orth_len (ortho_t U)]
  conv_lhs => rw [← orth_len (ortho_t V) x]
  rw [len2_sum, len2_sum, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sv_nn A (n-1)) (sv_mono A (show i.val ≤ n-1 by omega)) 2) (sq_nonneg _)

theorem sv_trans (A : Mat n) (i : ℕ) : sv Aᵀ i = sv A i := by
  unfold sv
  rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint]

theorem norm_eq_len (A : Mat n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖toEuclideanLin A x‖ ^ 2 = len2 (A *ᵥ x.ofLp) := by
  simp [EuclideanSpace.norm_sq_eq, toEuclideanLin, toLpLin_apply, len2_sum]

def restrictRows (A : Mat n) (R : Finset (Fin n)) : Mat n :=
  Matrix.of fun i j => if i ∈ R then A i j else 0

theorem rows_val (A : Mat n) (R : Finset (Fin n)) (x : Vec n) (i : Fin n) :
    (restrictRows A R *ᵥ x) i = if i ∈ R then (A *ᵥ x) i else 0 := by
  by_cases hi : i ∈ R <;> simp [restrictRows, mulVec, dotProduct, hi]

theorem sv_restrict (A : Mat n) (R : Finset (Fin n)) (k : ℕ) :
    sv (restrictRows A R) k ≤ sv A k := by
  unfold sv
  rw [← one_mul ((toEuclideanLin A).singularValues k)]
  apply LinearMap.singularValues_le_mul_of_norm_apply_le
  intro x
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_eq_len,
    norm_eq_len, len2_sum, len2_sum]
  refine sum_le_sum fun i _ => ?_
  rw [rows_val]
  split <;> simp [sq_nonneg]

end KE01
