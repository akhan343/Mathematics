module

public import TR31.Geometry
public import TR31.JacobianRank

/-!
# Columns of the secant Jacobian

The derivative in entry (j,k,l) is the determinant of the j-th restricted
matrix after replacing column l by the restriction of the k-th coordinate vector.
-/

@[expose] public section
noncomputable section
namespace TR31
open MvPolynomial

section Derivative

variable {R σ α : Type} [CommRing R] [DecidableEq α]

private theorem pderiv_prod_zero (i : σ) (S : Finset α) (f : α → MvPolynomial σ R)
    (h : ∀ a ∈ S, pderiv i (f a) = 0) : pderiv i (∏ a ∈ S, f a) = 0 := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, pderiv_one]
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, h a (Finset.mem_insert_self _ _),
      ih (fun b hb => h b (Finset.mem_insert_of_mem hb)), zero_mul, mul_zero, add_zero]

/-- If the derivative vanishes off one column, it acts just on that column. -/
theorem pderiv_det_of_column [Fintype α] (i : σ)
    (M : Matrix α α (MvPolynomial σ R)) (l : α)
    (h : ∀ a b, b ≠ l → pderiv i (M a b) = 0) :
    pderiv i M.det = (M.updateCol l (fun a => pderiv i (M a l))).det := by
  rw [Matrix.det_apply, Matrix.det_apply, map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul]
  congr 1
  rw [← Finset.prod_erase_mul Finset.univ (fun b => M (π b) b) (Finset.mem_univ l),
      ← Finset.prod_erase_mul Finset.univ
        (fun b => M.updateCol l (fun a => pderiv i (M a l)) (π b) b) (Finset.mem_univ l),
      pderiv_mul, pderiv_prod_zero i _ _ (fun b hb => h _ _ (Finset.mem_erase.mp hb).1),
      zero_mul, zero_add, Matrix.updateCol_self]
  congr 1
  exact Finset.prod_congr rfl fun b hb => (Matrix.updateCol_ne (Finset.mem_erase.mp hb).1).symm

end Derivative

variable {p N s : ℕ}

/-- The tangent matrix of an s-tuple of matrices, with ambient coordinates as rows. -/
def tangentMatrix {R : Type} [CommRing R] (x : Param p N s → R) :
    Matrix (Rows p N) (Param p N s) R :=
  Matrix.of fun I t => ((minorMatrix x t.1 I).updateCol t.2.2 fun a =>
    if Set.powersetCard.ofFinEmbEquiv.symm I a = t.2.1 then 1 else 0).det

theorem pderiv_pluckerSum (I : Rows p N) (j : Fin s) (k : Fin N) (l : Fin p) :
    pderiv (j,k,l) (pluckerSum p N s I) =
      tangentMatrix (X : Param p N s → MvPolynomial (Param p N s) ℂ) I (j,k,l) := by
  unfold pluckerSum
  rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [pderiv_det_of_column _ _ l]
    · simp [minorMatrix, pderiv_X, Pi.single_apply, tangentMatrix]
    · intro a b hb
      exact pderiv_X_of_ne (by simp [hb])
  · intro t _ ht
    rw [pderiv_det_of_column _ _ l]
    · apply Matrix.det_eq_zero_of_column_eq_zero l
      intro a
      rw [Matrix.updateCol_self]
      exact pderiv_X_of_ne (by simp [ht])
    · intro a b hb
      exact pderiv_X_of_ne (by simp [hb])

theorem jacobian_pluckerSum (p N s : ℕ) :
    jacobian (pluckerSum p N s) =
      tangentMatrix (X : Param p N s → MvPolynomial (Param p N s) ℂ) := by
  apply Matrix.ext
  rintro I ⟨j,k,l⟩
  exact pderiv_pluckerSum I j k l

theorem map_tangentMatrix {R K : Type} [CommRing R] [CommRing K]
    (f : R →+* K) (x : Param p N s → R) :
    (tangentMatrix x).map f = tangentMatrix (f ∘ x) := by
  ext I ⟨j,k,l⟩
  simp only [tangentMatrix, Matrix.map_apply, Matrix.of_apply, RingHom.map_det]
  congr 1
  ext a b
  by_cases h : b = l <;> by_cases h' : Set.powersetCard.ofFinEmbEquiv.symm I a = k <;>
    simp [RingHom.mapMatrix_apply, minorMatrix, h, h']

theorem jacobianAt_pluckerSum (x : Param p N s → ℂ) :
    jacobianAt (pluckerSum p N s) x = tangentMatrix x := by
  rw [jacobianAt, jacobian_pluckerSum, map_tangentMatrix]
  simp [Function.comp_def]

theorem jacobianAt_pluckerSum_apply (x : Param p N s → ℂ) (I : Rows p N)
    (j : Fin s) (k : Fin N) (l : Fin p) :
    jacobianAt (pluckerSum p N s) x I (j,k,l) =
      ((minorMatrix x j I).updateCol l fun a =>
        if Set.powersetCard.ofFinEmbEquiv.symm I a = k then 1 else 0).det := by
  rw [jacobianAt_pluckerSum]
  rfl

end TR31

