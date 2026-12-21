module
public import SP03.ConeVelocity

/-! Interpolate derivations on a countable family while fixing countably many complex numbers. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation
set_option maxHeartbeats 2400000
open MvPolynomial Cardinal
open scoped IntermediateField.algebraAdjoinAdjoin
variable {ι σ : Type} {K : Type} [Field K] [CharZero K] [Algebra K ℂ]

private theorem etale_eval {v : ι → ℂ} (hv : IsTranscendenceBasis K v) :
    (aeval (R:=K) v).toRingHom.FormallyEtale := by
  let A := Algebra.adjoin K (Set.range v)
  let F := IntermediateField.adjoin K (Set.range v)
  have : Algebra.FormallyEtale A F :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  have : Algebra.IsAlgebraic F ℂ := hv.isAlgebraic_field
  have : Algebra.FormallyEtale F ℂ := Algebra.FormallyEtale.of_isSeparable F ℂ
  have h : (algebraMap A ℂ).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr (.comp A F ℂ)
  let e : MvPolynomial ι K ≃+* A := hv.1.aevalEquiv.toRingEquiv
  have h' : e.toRingHom.FormallyEtale := by
    let := e.toRingHom.toAlgebra
    have j : MvPolynomial ι K ≃ₐ[MvPolynomial ι K] A := { e with commutes' := fun _ => rfl }
    exact Algebra.FormallyEtale.of_equiv j
  rw [show (aeval (R:=K) v).toRingHom = (algebraMap A ℂ).comp e.toRingHom from
    RingHom.ext fun p => (hv.1.algebraMap_aevalEquiv p).symm]
  exact h'.comp h

private theorem deriv_basis {v : ι → ℂ} (hv : IsTranscendenceBasis K v) (w : ι → ℂ) :
    ∃ D : Derivation K ℂ ℂ, ∀ i, D (v i) = w i := by
  let := (aeval (R:=K) v).toRingHom.toAlgebra
  have : IsScalarTower K (MvPolynomial ι K) ℂ :=
    IsScalarTower.of_algebraMap_eq fun q => ((aeval (R:=K) v).commutes q).symm
  have : Algebra.FormallyEtale (MvPolynomial ι K) ℂ := etale_eval hv
  let d := mkDerivation K w
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial ι K) ℂ
  let L := (d.liftKaehlerDifferential.liftBaseChange ℂ).comp e.symm.toLinearMap
  refine ⟨L.compDer (KaehlerDifferential.D K ℂ),fun i => ?_⟩
  change (d.liftKaehlerDifferential.liftBaseChange ℂ) (e.symm (KaehlerDifferential.D K ℂ (v i))) = _
  have h : v i = algebraMap (MvPolynomial ι K) ℂ (X i) := (aeval_X v i).symm
  rw [h,KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul,Derivation.liftKaehlerDifferential_comp_D]
  exact mkDerivation_X K w i

theorem supplies {ι σ : Type} [Countable ι] [Countable σ] (f : σ → ℂ) :
    ∃ u : ι → ℂ, AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range f)) u ∧
      ∀ w : ι → ℂ, ∃ θ : Derv, (∀ j, θ (f j)=0) ∧ ∀ i, θ (u i)=w i := by
  classical
  let L := IntermediateField.adjoin ℚ (Set.range f)
  have hc : #L ≤ ℵ₀ := by
    apply (IntermediateField.cardinalMk_adjoin_le ℚ (Set.range f)).trans
    exact sup_le (sup_le mk_le_aleph0 (mk_range_le.trans mk_le_aleph0)) le_rfl
  obtain ⟨s,a⟩ := exists_isTranscendenceBasis L ℂ
  have hC : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have b := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ a hc hC
  obtain ⟨e⟩ : Nonempty (ι ↪ s) := show #ι ≤ #s from
    mk_le_aleph0.trans (hC.le.trans_eq b)
  refine ⟨fun i => (e i).val,a.1.comp e e.injective,?_⟩
  intro w
  obtain ⟨D,t⟩ := deriv_basis a (Function.extend e w 0)
  refine ⟨D.restrictScalars ℚ,?_,fun i => (t (e i)).trans (e.injective.extend_apply _ _ _)⟩
  intro j
  exact D.map_algebraMap (⟨_,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self j)⟩ : L)

#print axioms supplies
end SP03.Series.PoleVariation
end
