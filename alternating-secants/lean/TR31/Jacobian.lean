module

public import TR31.JacobianRank
public import TR31.JacobianDerivation

/-!
# The Jacobian criterion for the dimension of a polynomial image

For a finite family of polynomials over a field of characteristic zero, the transcendence
degree of the generated subalgebra equals the row rank of the Jacobian over the rational
function field. No generic point in the ground field is assumed.
-/

public section
noncomputable section

namespace TR31
open MvPolynomial

variable {K σ ι : Type} [Field K] [Fintype σ]

/-- The chain rule for a derivation on a multivariable polynomial ring. -/
theorem derivation_polynomial {V : Type} [AddCommGroup V] [Module K V]
    [Module (MvPolynomial σ K) V] (D : Derivation K (MvPolynomial σ K) V)
    (f : MvPolynomial σ K) :
    D f = ∑ j, (pderiv j f) • D (X j) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [D.leibniz, hp, pderiv_mul, add_smul, Finset.sum_add_distrib,
      mul_comm _ (X i), mul_smul, ← Finset.smul_sum]
    simp [pderiv_X, Pi.single_apply, add_comm]

/-- The generic differential is the map from prescribed parameter derivatives to
derivatives of the component functions. -/
theorem genericJacobian_mulVec_derivation (F : ι → MvPolynomial σ K)
    (D : Derivation K (FractionRing (MvPolynomial σ K)) (FractionRing (MvPolynomial σ K))) :
    (genericJacobian F).mulVec
      (fun j ↦ D (algebraMap (MvPolynomial σ K) _ (X j))) =
      fun i ↦ D (algebraMap (MvPolynomial σ K) _ (F i)) := by
  funext i
  simpa only [Matrix.mulVec, dotProduct, genericJacobian_apply, Algebra.smul_def,
    Derivation.compAlgebraMap_apply] using
    (derivation_polynomial (D.compAlgebraMap (MvPolynomial σ K)) (F i)).symm

variable [CharZero K]

/-- Algebraic independence is equivalent to full row rank of the generic Jacobian. -/
theorem independent_iff_surjective (F : ι → MvPolynomial σ K) :
    AlgebraicIndependent K F ↔ Function.Surjective (genericJacobian F).mulVec := by
  let e := IsScalarTower.toAlgHom K (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
  have he : Function.Injective e := IsFractionRing.injective _ _
  constructor
  · intro h v
    obtain ⟨D, hD⟩ := prescribe_derivatives (h.map' he) v
    exact ⟨_, (genericJacobian_mulVec_derivation F D).trans (funext hD)⟩
  · intro h
    apply AlgebraicIndependent.of_comp e
    apply independent_of_prescribe
    intro v
    obtain ⟨w, hw⟩ := h v
    obtain ⟨D, hD⟩ := prescribe_derivatives ((algebraicIndependent_X σ K).map' he) w
    refine ⟨D, ?_⟩
    have hD' : (fun j ↦ D (algebraMap (MvPolynomial σ K) _ (X j))) = w := funext hD
    have hc := genericJacobian_mulVec_derivation F D
    rw [hD', hw] at hc
    exact congrFun hc.symm

variable [Fintype ι]

/-- A transcendence basis can be chosen among the components. Its size bounds the
transcendence degree by the generic rank. -/
theorem trdeg_le_rank (F : ι → MvPolynomial σ K) :
    (Algebra.trdeg K (Algebra.adjoin K (Set.range F))).toNat ≤ (genericJacobian F).rank := by
  let A := Algebra.adjoin K (Set.range F)
  let S : Set A := Subtype.val ⁻¹' Set.range F
  have hS : Algebra.adjoin K S = ⊤ := Algebra.adjoin_adjoin_coe_preimage (R := K) (s := Set.range F)
  have : Algebra.IsAlgebraic (Algebra.adjoin K S) A := by
    rw [hS]
    exact ⟨fun a ↦ isAlgebraic_algebraMap (A := A) (⟨a, trivial⟩ : (⊤ : Subalgebra K A))⟩
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := K) S
  have htfin : t.Finite := ((Set.finite_range F).preimage Subtype.val_injective.injOn).subset ht
  let := htfin.fintype
  have htF (a : t) : ∃ i : ι, F i = A.val a.val := ht a.property
  choose r hr using htF
  have hai : AlgebraicIndependent K (F ∘ r) := by
    rw [show F ∘ r = A.val ∘ ((↑) : t → A) from funext hr]
    exact hb.1.map' Subtype.val_injective
  have hrank := Matrix.mulVec_surjective_iff_rank_eq_card.mp
    ((independent_iff_surjective (F ∘ r)).mp hai)
  rw [← hb.cardinalMk_eq_trdeg, Cardinal.toNat_mk, Nat.card_eq_fintype_card, ← hrank]
  exact (genericJacobian F).rank_submatrix_le r id

/-- Taking a row basis of the generic Jacobian selects an algebraically independent
subfamily in the image coordinate ring. -/
theorem rank_le_trdeg (F : ι → MvPolynomial σ K) :
    (genericJacobian F).rank ≤ (Algebra.trdeg K (Algebra.adjoin K (Set.range F))).toNat := by
  let A := Algebra.adjoin K (Set.range F)
  have : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range F)
  obtain ⟨r, hr⟩ := exists_row_basis (genericJacobian F)
  have hli : LinearIndependent _ (genericJacobian (F ∘ r)).row := hr
  have hai := (independent_iff_surjective (F ∘ r)).mpr hli.mulVec_surjective
  let f : Fin (genericJacobian F).rank → A :=
    fun i ↦ ⟨F (r i), Algebra.subset_adjoin (Set.mem_range_self _)⟩
  have hf : AlgebraicIndependent K f := AlgebraicIndependent.of_comp A.val hai
  simpa only [Cardinal.toNat_mk, Nat.card_fin] using
    Cardinal.toNat_le_toNat hf.cardinalMk_le_trdeg trdeg_lt_aleph0_of_finiteType

/-- The dimension formula for finite polynomial families in characteristic zero. -/
theorem trdeg_eq_rank (F : ι → MvPolynomial σ K) :
    (Algebra.trdeg K (Algebra.adjoin K (Set.range F))).toNat = (genericJacobian F).rank :=
  le_antisymm (trdeg_le_rank F) (rank_le_trdeg F)

end TR31
