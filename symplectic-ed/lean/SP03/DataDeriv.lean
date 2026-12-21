module
public import SP03.Generic
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Cardinality

/-! Arbitrary directional derivatives on a Zariski dense set of data.
These are algebraic derivations over the rationals, not continuous derivatives. -/
@[expose] public section
namespace SP03
open MvPolynomial Cardinal
open scoped IntermediateField.algebraAdjoinAdjoin
variable {ι σ : Type}

theorem etale_eval {v : ι → ℂ} (hv : IsTranscendenceBasis ℚ v) :
    (aeval (R:=ℚ) v).toRingHom.FormallyEtale := by
  let A := Algebra.adjoin ℚ (Set.range v)
  let F := IntermediateField.adjoin ℚ (Set.range v)
  have : Algebra.FormallyEtale A F :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  have : Algebra.IsAlgebraic F ℂ := hv.isAlgebraic_field
  have : Algebra.FormallyEtale F ℂ := Algebra.FormallyEtale.of_isSeparable F ℂ
  have h : (algebraMap A ℂ).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr (.comp A F ℂ)
  let e : MvPolynomial ι ℚ ≃+* A := hv.1.aevalEquiv.toRingEquiv
  have h' : e.toRingHom.FormallyEtale := by
    let := e.toRingHom.toAlgebra
    have j : MvPolynomial ι ℚ ≃ₐ[MvPolynomial ι ℚ] A := { e with commutes' := fun _ => rfl }
    exact Algebra.FormallyEtale.of_equiv j
  rw [show (aeval (R:=ℚ) v).toRingHom = (algebraMap A ℂ).comp e.toRingHom from
    RingHom.ext fun p => (hv.1.algebraMap_aevalEquiv p).symm]
  exact h'.comp h

theorem deriv_basis {v : ι → ℂ} (hv : IsTranscendenceBasis ℚ v) (w : ι → ℂ) :
    ∃ D : Derivation ℚ ℂ ℂ, ∀ i, D (v i) = w i := by
  let := (aeval (R:=ℚ) v).toRingHom.toAlgebra
  have : IsScalarTower ℚ (MvPolynomial ι ℚ) ℂ :=
    IsScalarTower.of_algebraMap_eq fun q => ((aeval (R:=ℚ) v).commutes q).symm
  have : Algebra.FormallyEtale (MvPolynomial ι ℚ) ℂ := etale_eval hv
  let d := mkDerivation ℚ w
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ (MvPolynomial ι ℚ) ℂ
  let L := (d.liftKaehlerDifferential.liftBaseChange ℂ).comp e.symm.toLinearMap
  refine ⟨L.compDer (KaehlerDifferential.D ℚ ℂ),fun i => ?_⟩
  change (d.liftKaehlerDifferential.liftBaseChange ℂ) (e.symm (KaehlerDifferential.D ℚ ℂ (v i))) = _
  have h : v i = algebraMap (MvPolynomial ι ℚ) ℂ (X i) := (aeval_X v i).symm
  rw [h,KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul,Derivation.liftKaehlerDifferential_comp_D]
  exact mkDerivation_X ℚ w i

def freeData (u : σ → ℂ) := ∀ w : σ → ℂ, ∃ D : Derivation ℚ ℂ ℂ, ∀ i, D (u i) = w i

theorem independent_on_open [Finite σ] {P : (σ → ℂ) → Prop} (ho : OnOpen P) :
    ∃ u, AlgebraicIndependent ℚ u ∧ freeData u ∧ P u := by
  classical
  obtain ⟨p,hp,h⟩ := ho
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hC : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have hc := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hs mk_le_aleph0 hC
  have : Infinite s := aleph0_le_mk_iff.mp (hc ▸ hC.le)
  obtain ⟨f⟩ : Nonempty ((σ × ℕ) ↪ s) :=
    show #(σ × ℕ) ≤ #s from mk_le_aleph0.trans (aleph0_le_mk _)
  let row (i : σ) (n : ℕ) : ℂ := (f (i,n)).val
  have inf (i : σ) : (Set.range (row i)).Infinite :=
    Set.infinite_range_of_injective (fun _ _ e => congrArg Prod.snd (f.injective (Subtype.ext e)))
  by_contra! fail
  apply hp
  apply MvPolynomial.funext_set (fun i => Set.range (row i)) inf
  intro u hu
  rw [map_zero]
  by_contra ne
  choose n hn using fun i => hu i trivial
  let g := fun i => f (i,n i)
  have hg : Function.Injective g := fun _ _ e => congrArg Prod.fst (f.injective e)
  have agree : u = (fun y : s => y.val) ∘ g := funext fun i => (hn i).symm
  refine fail u (by rw [agree]; exact hs.1.comp g hg) (fun w => ?_) (h u ne)
  obtain ⟨D,hD⟩ := deriv_basis hs (Function.extend g w 0)
  refine ⟨D, fun i => ?_⟩
  rw [← hn i]
  exact (hD (g i)).trans (hg.extend_apply _ _ _)

theorem free_on_open [Finite σ] {P : (σ → ℂ) → Prop} (ho : OnOpen P) :
    ∃ u, freeData u ∧ P u := by
  obtain ⟨u,_,f,h⟩ := independent_on_open ho
  exact ⟨u,f,h⟩

end SP03
