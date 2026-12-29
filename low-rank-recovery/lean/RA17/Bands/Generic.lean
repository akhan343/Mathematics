module

public import RA17.Bands.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Generic conjugate-symmetric coefficients

Start with a finite list of independent real numbers. In each two-cycle
make a conjugate pair by an invertible change over the algebraic numbers.
At fixed points the same substitution multiplies by two. The output is
algebraically independent over the rationals as a list of complex numbers.
-/

@[expose] public section
noncomputable section
namespace RA17.Bands
namespace Generic
open Cardinal MvPolynomial

theorem independent_reals (ι : Type) [Finite ι] :
    ∃ x : ι → ℝ, AlgebraicIndependent ℚ x := by
  obtain ⟨κ,u,h⟩ := exists_isTranscendenceBasis' ℚ ℝ
  have hR : ℵ₀ < #ℝ := mk_real.symm ▸ aleph0_lt_continuum
  have hQ : #ℚ ≤ ℵ₀ := mk_le_aleph0
  have he : Nonempty κ := by
    apply h.nonempty_iff_transcendental.mpr
    rw [Algebra.transcendental_iff_not_isAlgebraic]
    intro ha
    have hu := Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℝ
    rw [max_eq_right hQ] at hu
    exact hR.not_ge hu
  have hk : ℵ₀ ≤ #κ := by
    by_contra! hn
    have hu := h.lift_cardinalMk_eq_max_lift
    simp only [lift_id] at hu
    exact hR.not_ge (hu.le.trans (max_le (max_le hQ hn.le) le_rfl))
  obtain ⟨f⟩ := (le_def ι κ).mp (mk_le_aleph0.trans hk)
  exact ⟨_,h.1.comp f f.injective⟩

private lemma invert_mix {A : Type} [CommRing A] {j r : A}
    (hj : j^2 = -1) (hr : 4*r = 1) (x y : A) :
    let u := r * (x+y-j*(x-y))
    let v := r * (y+x-j*(y-x))
    u + v + j*(u-v) = x := by
  dsimp
  linear_combination x * hr - 2*r*(x-y)*hj

theorem mix {ι : Type} (s : ι → ι) (hs : Function.Involutive s)
    (x : ι → ℂ) (hx : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℚ (fun i => x i + x (s i) + Complex.I * (x i - x (s i))) := by
  let K := algebraicClosure ℚ ℂ
  let j : K := ⟨Complex.I,mem_algebraicClosure_iff.mpr (by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    exact isAlgebraic_one.neg)⟩
  let r : K := 1/4
  have hj : j^2 = -1 := by
    apply Subtype.ext
    exact Complex.I_sq
  have hr : 4*r = 1 := by unfold r; norm_num
  have hJ : (C j : MvPolynomial ι K)^2 = -1 := by rw [← map_pow,hj,map_neg,map_one]
  have hR : 4*(C r : MvPolynomial ι K) = 1 := by
    simpa only [map_mul,map_one,map_ofNat] using congrArg (C : K →+* MvPolynomial ι K) hr
  let F : ι → MvPolynomial ι K := fun i => X i + X (s i) + C j * (X i - X (s i))
  let G : ι → MvPolynomial ι K := fun i => C r * (X i + X (s i) - C j * (X i - X (s i)))
  have hfg : (aeval G).comp (aeval F) = AlgHom.id K (MvPolynomial ι K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, F, map_add, map_mul, map_sub, aeval_C,
      algebraMap_eq, AlgHom.id_apply]
    unfold G
    rw [hs i]
    exact invert_mix hJ hR _ _
  have hf : AlgebraicIndependent K F := by
    intro P Q h
    have hh := congrArg (aeval G) h
    change ((aeval G).comp (aeval F)) P = ((aeval G).comp (aeval F)) Q at hh
    rwa [hfg] at hh
  have hh := hx.algebraicClosure.aeval_of_algebraicIndependent hf
  have he : (fun i => aeval x (F i)) =
      (fun i => x i + x (s i) + Complex.I * (x i - x (s i))) := by
    funext i
    simp only [F,map_add,map_sub,map_mul,aeval_C,aeval_X]
    rfl
  rw [← he]
  exact hh.restrictScalars (algebraMap ℚ K).injective

end Generic

/-- The two last coordinates are free, even after all coefficients
indexed by slots, including the unused slots, have been chosen. -/
theorem generic (d : ℕ) :
    ∃ (q : Slot d → ℂ) (a b : ℂ), (∀ i, q (flip i) = star (q i)) ∧
      AlgebraicIndependent ℚ (Sum.elim q (fun x : Bool => if x then a else b)) := by
  obtain ⟨x,hx⟩ := Generic.independent_reals (Slot d ⊕ Bool)
  let s : Slot d ⊕ Bool → Slot d ⊕ Bool := Sum.map flip id
  have hs : Function.Involutive s := by
    rintro (⟨i,j,k⟩|b)
    · simp [s,flip]
    · rfl
  let y : Slot d ⊕ Bool → ℂ := fun i => x i
  have hy : AlgebraicIndependent ℚ y :=
    hx.map' (f := Complex.ofRealHom.toRatAlgHom) Complex.ofReal_injective
  let v (i) := y i + y (s i) + Complex.I * (y i - y (s i))
  refine ⟨fun i => v (.inl i),v (.inr true),v (.inr false),?_,?_⟩
  · intro i
    change v (s (.inl i)) = star (v (.inl i))
    simp only [v,hs _,y,Complex.star_def,map_add,map_mul,map_sub,Complex.conj_ofReal,
      Complex.conj_I]
    ring
  · have he : Sum.elim (fun i => v (.inl i))
        (fun b : Bool => if b then v (.inr true) else v (.inr false)) = v := by
      funext i
      rcases i with _|(_|_) <;> rfl
    rw [he]
    exact Generic.mix _ hs y hy

#print axioms Generic.independent_reals
#print axioms Generic.mix
#print axioms generic

end RA17.Bands
