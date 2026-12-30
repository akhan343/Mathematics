import KE01.Imports

noncomputable section
open Matrix Finset
namespace KE01

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

/-- Squared Euclidean length. -/
def len2 (x : Vec n) := x ⬝ᵥ x

/-- Zero-based, nonincreasing singular values. -/
def sv (A : Mat n) (j : ℕ) : ℝ := (toEuclideanLin A).singularValues j

theorem len2_sum (x : Vec n) : len2 x = ∑ j, (x j)^2 := by
  simp only [len2, dotProduct, sq]

theorem len2_nonneg (x : Vec n) : 0 ≤ len2 x := by
  rw [len2_sum]
  exact sum_nonneg fun i _ => sq_nonneg _

end KE01
