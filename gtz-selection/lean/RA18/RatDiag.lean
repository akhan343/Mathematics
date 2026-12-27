module
public import RA18.Rational
@[expose] public section

/-! Rational entries of the orthogonal projection onto a rational subspace. -/
open Matrix
open scoped MatrixOrder
noncomputable section

namespace RA18.Uniform

/-- Although the normalized frame can be irrational, its projection can
be computed using the inverse of the rational Gram matrix. -/
theorem rational_projection {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℚ) (ha : full (liftQ A)) :
    (A * (Aᵀ * A)⁻¹ * Aᵀ).map (Rat.castHom ℝ) =
      normalizeFrame (liftQ A) * (normalizeFrame (liftQ A))ᵀ := by
  let f := Rat.castHom ℝ
  have hu : IsUnit (Aᵀ * A).det := isUnit_iff_ne_zero.mpr ((lift_full A).mp ha)
  have hi : ((Aᵀ * A)⁻¹).map f = ((Aᵀ * A).map f)⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← Matrix.map_mul, nonsing_inv_mul _ hu]
    exact Matrix.map_one _ (map_zero f) (map_one f)
  have hs : (root (liftQ A))⁻¹ᵀ = (root (liftQ A))⁻¹ := by
    have hp : (root (liftQ A)).PosSemidef :=
      nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    exact isHermitian_iff_isSymm.mp hp.1.inv
  rw [Matrix.map_mul, Matrix.map_mul, hi, Matrix.map_mul]
  change liftQ A * ((liftQ A)ᵀ * liftQ A)⁻¹ * (liftQ A)ᵀ = _
  rw [← root_sq, Matrix.mul_inv_rev, normalizeFrame, transpose_mul, hs]
  simp only [Matrix.mul_assoc]

theorem rational_diag {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℚ) (ha : full (liftQ A)) :
    ∀ i, ∃ q : ℚ, (q : ℝ) = (normalizeFrame (liftQ A) * (normalizeFrame (liftQ A))ᵀ) i i := by
  intro i
  exact ⟨(A * (Aᵀ * A)⁻¹ * Aᵀ) i i, congrFun (congrFun (rational_projection A ha) i) i⟩

#print axioms rational_projection
#print axioms rational_diag

end RA18.Uniform
