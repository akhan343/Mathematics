module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Specialization of a polynomial matrix

A nonzero maximal minor supplies a witness for the generic rank over an infinite field.
The rank transfer lemma also applies to integer matrices and finite-field reductions.
-/

@[expose] public section
noncomputable section
namespace TR31
open MvPolynomial

variable {ι σ K : Type} [Field K]

/-- The polynomial Jacobian has one row per coordinate function. -/
def jacobian (F : ι → MvPolynomial σ K) : Matrix ι σ (MvPolynomial σ K) :=
  Matrix.of fun i j ↦ pderiv j (F i)

/-- The Jacobian over the field of rational functions in the parameter variables. -/
def genericJacobian (F : ι → MvPolynomial σ K) : Matrix ι σ (FractionRing (MvPolynomial σ K)) :=
  (jacobian F).map (algebraMap _ (FractionRing (MvPolynomial σ K)))

/-- Evaluation of the Jacobian at a parameter point. -/
def jacobianAt (F : ι → MvPolynomial σ K) (x : σ → K) : Matrix ι σ K :=
  (jacobian F).map (eval x)

@[simp] theorem jacobian_apply (F : ι → MvPolynomial σ K) (i : ι) (j : σ) :
    jacobian F i j = pderiv j (F i) := rfl

@[simp] theorem genericJacobian_apply (F : ι → MvPolynomial σ K) (i : ι) (j : σ) :
    genericJacobian F i j =
      algebraMap _ (FractionRing (MvPolynomial σ K)) (pderiv j (F i)) := rfl

@[simp] theorem jacobianAt_apply (F : ι → MvPolynomial σ K) (x : σ → K) (i : ι) (j : σ) :
    jacobianAt F x i j = eval x (pderiv j (F i)) := rfl

variable [Fintype ι] [Fintype σ]

/-- Choose independent rows that span the row space. -/
theorem exists_row_basis (M : Matrix ι σ K) :
    ∃ r : Fin M.rank → ι, LinearIndependent K (M.row ∘ r) := by
  obtain ⟨κ, a, ha, heq, hli⟩ := exists_linearIndependent' K M.row
  let := Fintype.ofInjective a ha
  have hcard : Fintype.card κ = M.rank := by
    rw [← finrank_span_eq_card hli, heq, M.finrank_span_range_row]
  let e : Fin M.rank ≃ κ := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  exact ⟨a ∘ e, hli.comp e e.injective⟩

/-- A matrix over a field admits a nonzero minor whose order is its rank. -/
theorem exists_minor_of_rank (M : Matrix ι σ K) :
    ∃ (r : Fin M.rank → ι) (c : Fin M.rank → σ), (M.submatrix r c).det ≠ 0 := by
  obtain ⟨r, hr⟩ := exists_row_basis M
  let B := M.submatrix r id
  have hB : B.transpose.rank = M.rank := by
    rw [Matrix.rank_transpose, LinearIndependent.rank_matrix (M := B) hr, Fintype.card_fin]
  obtain ⟨c, hc⟩ := exists_row_basis B.transpose
  let e : Fin M.rank ≃ Fin B.transpose.rank := finCongr hB.symm
  let A := M.submatrix r (c ∘ e)
  have hA : LinearIndependent K A.transpose.row := hc.comp e e.injective
  obtain ⟨Q, hQ⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hA.mulVec_surjective
  have hu : IsUnit A.transpose := .of_mul_eq_one Q hQ
  refine ⟨r, c ∘ e, ?_⟩
  simpa only [Matrix.det_transpose, A] using ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

/-- Any specialization into a field has rank at most that after an injective coefficient map. -/
theorem rank_map_le_of_injective {R L : Type} [CommRing R] [Field L] (M : Matrix ι σ R)
    (f : R →+* K) (g : R →+* L) (hg : Function.Injective g) :
    (M.map f).rank ≤ (M.map g).rank := by
  obtain ⟨r, c, h⟩ := exists_minor_of_rank (M.map f)
  rw [← f.map_det_submatrix] at h
  have hg' : ((M.map g).submatrix r c).det ≠ 0 := by
    rw [← g.map_det_submatrix, ne_eq, map_eq_zero_iff g hg]
    exact fun hz ↦ h (by rw [hz, map_zero])
  simpa only [Matrix.rank_of_det_ne_zero hg', Fintype.card_fin] using
    (M.map g).rank_submatrix_le r c

/-- Over an infinite field a specialization attaining generic rank always exists. -/
theorem exists_rank_eval_eq {τ : Type} [Infinite K] (M : Matrix ι σ (MvPolynomial τ K)) :
    ∃ x : τ → K, (M.map (eval x)).rank =
      (M.map (algebraMap _ (FractionRing (MvPolynomial τ K)))).rank := by
  let g := algebraMap (MvPolynomial τ K) (FractionRing (MvPolynomial τ K))
  obtain ⟨r, c, h⟩ := exists_minor_of_rank (M.map g)
  rw [← g.map_det_submatrix] at h
  have hx : ∃ x : τ → K, eval x (M.submatrix r c).det ≠ 0 := by
    by_contra! he
    exact h (by rw [MvPolynomial.funext (p := (M.submatrix r c).det) (q := 0) (fun x ↦ by rw [he, map_zero]), map_zero])
  obtain ⟨x, hx⟩ := hx
  rw [(eval x).map_det_submatrix] at hx
  refine ⟨x, le_antisymm
    (rank_map_le_of_injective M _ g (IsFractionRing.injective _ _)) ?_⟩
  simpa only [Matrix.rank_of_det_ne_zero hx, Fintype.card_fin] using
    (M.map (eval x)).rank_submatrix_le r c

theorem rank_jacobianAt_le (F : ι → MvPolynomial σ K) (x : σ → K) :
    (jacobianAt F x).rank ≤ (genericJacobian F).rank :=
  rank_map_le_of_injective (jacobian F) _ _ (IsFractionRing.injective _ _)

theorem exists_rank_jacobianAt_eq [Infinite K] (F : ι → MvPolynomial σ K) :
    ∃ x, (jacobianAt F x).rank = (genericJacobian F).rank :=
  exists_rank_eval_eq (jacobian F)

end TR31
