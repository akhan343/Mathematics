import KE01.Kernel
import KE01.Stack

/-! Terminal compression uses a union of whole rows and columns. -/
noncomputable section
open Matrix Finset
namespace KE01
variable {n : ℕ}

def colCut (A : Mat n) (C : Finset (Fin n)) := (restrictRows Aᵀ C)ᵀ

/-- Keep the columns C together with all rows I. -/
def cross (A : Mat n) (C I : Finset (Fin n)) :=
  colCut A C + restrictRows (colCut A Cᶜ) I

def thick (A : Mat n) (d : ℕ) := univ.filter fun j => d < rowWidth Aᵀ j
def light (A : Mat n) (d : ℕ) := colCut A (thick A d)ᶜ
def terminal (A : Mat n) (d k : ℕ) :=
  cross A (thick A d) (keep (light A d) (2*d*k))

theorem thick_count (A : Mat n) (d : ℕ) :
    (thick A d).card * d ≤ nnz A := by
  calc
    _ = ∑ _j ∈ thick A d, d := by simp
    _ ≤ ∑ j ∈ thick A d, rowWidth Aᵀ j := sum_le_sum fun _ hj => (mem_filter.mp hj).2.le
    _ ≤ nnz Aᵀ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
    _ = _ := nnz_trans A

theorem light_thin (A : Mat n) (d : ℕ) : Thin (light A d) d := by
  intro j
  by_cases h : d < rowWidth Aᵀ j
  · have hj : j ∈ thick A d := mem_filter.mpr ⟨mem_univ _, h⟩
    simp [light, colCut, restrictRows, hj, colsOf]
  · have hj : j ∉ thick A d := by simp [thick, h]
    have he : (light A d)ᵀ j = Aᵀ j := by
      funext a
      simp [light, colCut, restrictRows, hj]
    unfold colsOf
    rw [he]
    exact le_of_not_gt h

theorem colCut_apply (A : Mat n) (C : Finset (Fin n)) (i j : Fin n) :
    colCut A C i j = if j ∈ C then A i j else 0 := rfl

theorem cross_apply (A : Mat n) (C I : Finset (Fin n)) (i j : Fin n) :
    cross A C I i j = if j ∈ C ∨ i ∈ I then A i j else 0 := by
  by_cases h : j ∈ C <;> simp [cross, restrictRows, colCut, h]

theorem mask_error (A : Mat n) (d k : ℕ) (x : Vec n) :
    len2 ((A - terminal A d k) *ᵥ x) ≤ 2*d*sv A k ^ 2 * len2 x := by
  have he : A - terminal A d k = remainder (light A d) (2*d*k) := by
    ext i j
    rw [Matrix.sub_apply, terminal, cross_apply, rem_row]
    by_cases hi : i ∈ keep (light A d) (2*d*k) <;> simp [hi]
    · by_cases hj : j ∈ thick A d <;> simp [light, colCut_apply, hj]
  have hs : sv (light A d) k ≤ sv A k := by
    rw [light, colCut, sv_trans]
    exact (sv_restrict _ _ _).trans_eq (sv_trans A k)
  rw [he]
  refine (thin_bound (rem_thin (light_thin A d) _) (by positivity : 0 ≤ 2*sv (light A d) k ^ 2)
    (rem_bound (light_thin A d)) x).trans ?_
  apply mul_le_mul_of_nonneg_right _ (len2_nonneg _)
  rw [← mul_assoc, mul_comm (d:ℝ)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sv_nn _ _) hs _) (by positivity)

theorem terminal_sandwich {A : Mat n} {d k : ℕ} {u : ℝ}
    (hu : d * sv A k ^ 2 ≤ u) (x : Vec n) :
    Stack.ridge A u x ≤ 5 * Stack.ridge (terminal A d k) u x ∧
    Stack.ridge (terminal A d k) u x ≤ 5 * Stack.ridge A u x := by
  apply Stack.mask_compare _ x
  intro y
  exact (mask_error A d k y).trans (mul_le_mul_of_nonneg_right (by linarith) (len2_nonneg _))

theorem restrict_rank (A : Mat n) (I : Finset (Fin n)) : (restrictRows A I).rank ≤ A.rank := by
  have he : restrictRows A I = diagonal (fun i => if i ∈ I then (1:ℝ) else 0) * A := by
    ext i j
    rw [diagonal_mul]
    by_cases hi : i ∈ I <;> simp [restrictRows, hi]
  rw [he]
  exact rank_mul_le_right _ _

theorem colCut_rank (A : Mat n) (C : Finset (Fin n)) : (colCut A C).rank ≤ A.rank := by
  rw [colCut, rank_transpose]
  exact (restrict_rank _ _).trans_eq (rank_transpose _)

theorem cross_rank (A : Mat n) (C I : Finset (Fin n)) : (cross A C I).rank ≤ 2 * A.rank := by
  rw [two_mul]
  exact (rank_add_le _ _).trans (Nat.add_le_add (colCut_rank _ _)
    ((restrict_rank _ _).trans (colCut_rank _ _)))

end KE01
