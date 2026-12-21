module
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Funext

/-! Generic truth of an existential polynomial system over the complex numbers.
The projection is made on prime spectra. Lifting a complex point requires
the Nullstellensatz in addition to the constructibility of the image. -/
@[expose] public section
noncomputable section
namespace SP03
open MvPolynomial PrimeSpectrum Topology

variable {σ τ : Type}

def OnOpen (P : (σ → ℂ) → Prop) : Prop :=
  ∃ p : MvPolynomial σ ℂ, p ≠ 0 ∧ ∀ u, eval u p ≠ 0 → P u

theorem OnOpen.mono {P Q : (σ → ℂ) → Prop} (h : OnOpen P) (f : ∀ u, P u → Q u) :
    OnOpen Q := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨p,hp,fun u hu => f u (e u hu)⟩

theorem OnOpen.and {P Q : (σ → ℂ) → Prop} (h : OnOpen P) (k : OnOpen Q) :
    OnOpen fun u => P u ∧ Q u := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,f⟩ := k
  refine ⟨p*q,mul_ne_zero hp hq,fun u hu => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hu
  exact ⟨e u hu.1, f u hu.2⟩

theorem OnOpen.exists {P : (σ → ℂ) → Prop} (h : OnOpen P) : ∃ u, P u := by
  obtain ⟨p,hp,e⟩ := h
  by_contra! hempty
  exact hp (MvPolynomial.funext fun u => by
    rw [map_zero]
    exact of_not_not fun hne => hempty u (e u hne))

def originPrime (σ : Type) : PrimeSpectrum (MvPolynomial σ ℂ) :=
  ⟨⊥,inferInstance⟩

theorem open_of_constructible {S : Set (PrimeSpectrum (MvPolynomial σ ℂ))}
    (hc : IsConstructible S) (h : originPrime σ ∈ S) :
    OnOpen fun u : σ → ℂ => pointToPoint (k:=ℂ) u ∈ S := by
  obtain ⟨D,rfl⟩ := exists_constructibleSetData_iff.mpr hc
  obtain ⟨c,hc,hg,hf⟩ := Set.mem_iUnion₂.mp h
  change Set.range c.g ⊆ (↑(⊥ : Ideal (MvPolynomial σ ℂ)) : Set _) at hg
  refine ⟨c.f, fun e => hf ?_,fun u hu => Set.mem_iUnion₂.mpr ⟨c,hc,?_,?_⟩⟩
  · rw [mem_zeroLocus, Set.singleton_subset_iff, e]
    exact Ideal.zero_mem _
  · rw [mem_zeroLocus]
    intro p hp
    have z : p = 0 := Ideal.mem_bot.mp (hg hp)
    rw [z]
    exact Ideal.zero_mem _
  · rw [mem_zeroLocus, Set.singleton_subset_iff]
    simpa [pointToPoint,mem_vanishingIdeal_singleton_iff,aeval_eq_eval] using hu

def baseIn (σ τ : Type) : MvPolynomial σ ℂ →+* MvPolynomial (σ ⊕ τ) ℂ :=
  (rename Sum.inl).toRingHom

theorem baseIn_fp [Finite σ] [Finite τ] : (baseIn σ τ).FinitePresentation := by
  apply RingHom.FinitePresentation.of_finiteType.mp
  apply RingHom.FiniteType.of_comp_finiteType (f:=algebraMap ℂ (MvPolynomial σ ℂ))
  have e : (baseIn σ τ).comp (algebraMap ℂ (MvPolynomial σ ℂ)) =
      algebraMap ℂ (MvPolynomial (σ ⊕ τ) ℂ) := by
    exact RingHom.ext fun r => (rename (R:=ℂ) (Sum.inl : σ → σ ⊕ τ)).commutes r
  rw [e, RingHom.finiteType_algebraMap]
  infer_instance

def projection (E : Set (MvPolynomial (σ ⊕ τ) ℂ)) :=
  comap (baseIn σ τ) '' PrimeSpectrum.zeroLocus E

theorem projection_constructible [Finite σ] [Finite τ]
    (E : Set (MvPolynomial (σ ⊕ τ) ℂ)) : IsConstructible (projection E) := by
  apply isConstructible_comap_image baseIn_fp
  exact ((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible
    (isClosed_zeroLocus E).isOpen_compl).of_compl

theorem pt_mem (u : σ → ℂ) (p : MvPolynomial σ ℂ) :
    p ∈ (pointToPoint (k:=ℂ) u).asIdeal ↔ eval u p = 0 := by
  rw [pointToPoint,mem_vanishingIdeal_singleton_iff,aeval_eq_eval]

theorem projection_iff [Finite σ] [Finite τ] (E : Set (MvPolynomial (σ ⊕ τ) ℂ))
    (u : σ → ℂ) :
    pointToPoint (k:=ℂ) u ∈ projection E ↔
    ∃ x : τ → ℂ, ∀ p ∈ E, eval (Sum.elim u x) p = 0 := by
  constructor
  · rintro ⟨q,hq,he⟩
    obtain ⟨M,hm,le⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    obtain ⟨y,hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hm
    have mem : ∀ p ∈ q.asIdeal, eval y p = 0 := fun p hp =>
      (pt_mem y p).mp (by change p ∈ MvPolynomial.vanishingIdeal ℂ {y}; rw [← hy]; exact le hp)
    have agree : ∀ i, y (Sum.inl i) = u i := by
      intro i
      let p := X i - C (u i)
      have h : p ∈ (comap (baseIn σ τ) q).asIdeal := by
        rw [he,pt_mem]
        simp [p]
      have e := mem (baseIn σ τ p) h
      simpa [baseIn,p, sub_eq_zero] using e
    have e : Sum.elim u (y ∘ Sum.inr) = y := by
      funext i
      cases i with
      | inl a => exact (agree a).symm
      | inr b => rfl
    exact ⟨y ∘ Sum.inr,fun p hp => by rw [e]; exact mem p (hq hp)⟩
  · rintro ⟨x,hx⟩
    refine ⟨pointToPoint (k:=ℂ) (Sum.elim u x),fun p hp => (pt_mem _ _).mpr (hx p hp),?_⟩
    apply PrimeSpectrum.ext
    ext p
    rw [comap_asIdeal, Ideal.mem_comap, pt_mem, pt_mem]
    exact iff_of_eq (congrArg (· = 0) (eval_rename Sum.inl (Sum.elim u x) p))

theorem generic_projection [Finite σ] [Finite τ] (E : Set (MvPolynomial (σ ⊕ τ) ℂ)) :
    OnOpen fun u => (∃ x : τ → ℂ, ∀ p ∈ E, eval (Sum.elim u x) p = 0) ↔
      originPrime σ ∈ projection E := by
  have hc := projection_constructible E
  by_cases h : originPrime σ ∈ projection E
  · exact (open_of_constructible hc h).mono fun u hu =>
      (projection_iff E u).symm.trans (iff_of_true hu h)
  · exact (open_of_constructible hc.compl h).mono fun u hu =>
      (projection_iff E u).symm.trans (iff_of_false hu h)

end SP03
end
