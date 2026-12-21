module
public import SP03.Blocks
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Localization.Cardinality

/-! Modular transfer of simple points for integer data. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeLift
open Matrix
variable {p m : ℕ} [Fact p.Prime]

open Cardinal

theorem embedding_of_size (K : Type) [Field K] [CharZero K] (k : #K ≤ #ℂ) :
    Nonempty (K →+* ℂ) := by
  obtain ⟨s,a⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨t,b⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hi : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have h : #s ≤ #t := (Cardinal.mk_set_le _).trans
    (k.trans_eq (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ b mk_le_aleph0 hi))
  obtain ⟨i⟩ := h
  let u := (Subtype.val : s → K)
  let w := (Subtype.val : t → ℂ) ∘ i
  have q : AlgebraicIndependent ℚ w := b.1.comp _ i.injective
  let R := ↥(Algebra.adjoin ℚ (Set.range u))
  let f : R →+* ℂ := (MvPolynomial.aeval (R:=ℚ) w).toRingHom.comp a.1.aevalEquiv.symm.toRingEquiv.toRingHom
  let : Algebra R ℂ := f.toAlgebra
  have : Module.IsTorsionFree R ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      ((show Function.Injective (MvPolynomial.aeval (R:=ℚ) w) from q).comp
        a.1.aevalEquiv.symm.injective)
  have : Algebra.IsAlgebraic R K := a.isAlgebraic
  exact ⟨(IsAlgClosed.lift : K →ₐ[R] ℂ).toRingHom⟩

theorem integral_embedding (p : ℕ) [Fact p.Prime] :
    ∃ f : ℤ_[p] →+* ℂ, Function.Injective f := by
  let K := FractionRing ℤ_[p]
  let i (x : ℤ_[p]) (n : ℕ) := (PadicInt.toZModPow n x).val
  have h : Function.Injective i := fun _ _ e =>
    PadicInt.ext_of_toZModPow.mp fun n => ZMod.val_injective _ (congrFun e n)
  have k : #K ≤ #ℂ := by
    unfold K
    rw [Cardinal.mk_fractionRing,mk_complex,← aleph0_power_aleph0,← mk_nat,Cardinal.power_def]
    exact Cardinal.mk_le_of_injective h
  obtain ⟨j⟩ := embedding_of_size K k
  exact ⟨j.comp (algebraMap ℤ_[p] K),j.injective.comp (IsFractionRing.injective _ _)⟩

def residue (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ZMod p :=
  (ZMod.castHom (by simp : p ∣ p^1) (ZMod p)).comp (PadicInt.toZModPow 1)

theorem residue_seq {f : ℕ → ℤ} (h : ∀ i, (p:ℤ)^i ∣ f (i+1) - f i) :
    residue p (PadicInt.ofIntSeq f (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f p h)) =
      (f 1 : ZMod p) := by
  rw [residue,RingHom.comp_apply,PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f p h,map_intCast]

end SP03.PrimeLift
