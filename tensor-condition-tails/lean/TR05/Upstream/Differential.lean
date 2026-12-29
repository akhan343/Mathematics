import TR05.Upstream.Algebra
/- Adaptation of OpenProblemsInNLA TR-06. Original notices below.
See lean/NOTICE.md for source and modifications. -/
set_option linter.all false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 2048


/-- Package the localization instances before specializing the base ring. -/
def TR05.localizedUnramified {R : Type*} (S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] (t : R) : Prop :=
  Algebra.FormallyUnramified (Localization.Away t)
    (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t)))

-- NLA.Proofs.TR06.UnramifiedDifferentialGoodLocus
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Actual unramified addition-coordinate localization gives a genuine injective
pivot-addition derivative, with no Jacobian certificate supplied as data.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NLA.TR06 NLA.TR06.Segre NLA.TR06.Proposed
namespace NLA.Proofs.TR06.UnramifiedDifferential

variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

def sourceJet (q₀ : Fin r → TensorIndex d n) (j₀ : Fin d)
    (z v : Parameter ℂ q₀) : SegreSource d n r →ₐ[ℂ] TrivSqZeroExt ℂ ℂ :=
  (pivotJet z v).comp (pivotSourceHom q₀ j₀)

def sourceCharacter (q₀ : Fin r → TensorIndex d n) (j₀ : Fin d)
    (z : Parameter ℂ q₀) : SegreSource d n r →ₐ[ℂ] ℂ :=
  (MvPolynomial.aeval (R := ℂ) (fun c => z c)).comp (pivotSourceHom q₀ j₀)

def sourceDirection (q₀ : Fin r → TensorIndex d n) (j₀ : Fin d)
    (z v : Parameter ℂ q₀) : SegreSource d n r →+ ℂ :=
  (TrivSqZeroExt.sndHom ℂ ℂ).toAddMonoidHom.comp
    (sourceJet q₀ j₀ z v).toRingHom.toAddMonoidHom

@[simp] theorem sourceJet_fst (q₀ : Fin r → TensorIndex d n) (j₀ : Fin d)
    (z v : Parameter ℂ q₀) (s : SegreSource d n r) :
    (sourceJet q₀ j₀ z v s).fst = sourceCharacter q₀ j₀ z s :=
  pivotJet_fst z v (pivotSourceHom q₀ j₀ s)

theorem sourceDirection_leibniz (q₀ : Fin r → TensorIndex d n) (j₀ : Fin d)
    (z v : Parameter ℂ q₀) (a b : SegreSource d n r) :
    sourceDirection q₀ j₀ z v (a*b) =
      sourceCharacter q₀ j₀ z a * sourceDirection q₀ j₀ z v b +
      sourceCharacter q₀ j₀ z b * sourceDirection q₀ j₀ z v a := by
  change (sourceJet q₀ j₀ z v (a*b)).snd = _
  rw [map_mul]
  change (sourceJet q₀ j₀ z v a).fst * (sourceJet q₀ j₀ z v b).snd +
    (sourceJet q₀ j₀ z v a).snd * (sourceJet q₀ j₀ z v b).fst = _
  rw [sourceJet_fst, sourceJet_fst]
  change _ = sourceCharacter q₀ j₀ z a * (sourceJet q₀ j₀ z v b).snd +
    sourceCharacter q₀ j₀ z b * (sourceJet q₀ j₀ z v a).snd
  ring

/-- Character evaluation of every ambient polynomial is literally evaluation
at the actual tensor sum, on the entire addition-image base algebra. -/
theorem sourceCharacter_addition_polynomial (q₀ : Fin r → TensorIndex d n) (j₀ : Fin d)
    (z : Parameter ℂ q₀) (p : MvPolynomial (TensorIndex d n) ℂ) :
    sourceCharacter q₀ j₀ z (additionAlgebraHom d n r p) =
      MvPolynomial.eval (fun q => sum q₀ z q) p := by
  have h : (sourceCharacter q₀ j₀ z).comp (additionAlgebraHom d n r) =
      MvPolynomial.aeval (R := ℂ) (fun q => sum q₀ z q) := by
    apply MvPolynomial.algHom_ext
    intro q
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    change (MvPolynomial.aeval (R := ℂ) (fun c => z c))
      (pivotSourceHom q₀ j₀ (additionAlgebraHom d n r (MvPolynomial.X q))) = _
    rw [pivotSourceHom_addition]
    exact eval_sumPolynomial q₀ z q
  exact AlgHom.congr_fun h p

/-- A derivative-kernel vector annihilates the whole actual addition-image
base algebra, proved by polynomial generation rather than an extra assumption. -/
theorem sourceDirection_base_zero_of_coordinate_jets (q₀ : Fin r → TensorIndex d n) (j₀ : Fin d)
    (z v : Parameter ℂ q₀)
    (hsum : ∀ q, (pivotJet z v (sumPolynomial ℂ q₀ q)).snd = 0) :
    ∀ b : AdditionImage d n r,
      sourceDirection q₀ j₀ z v (algebraMap (AdditionImage d n r) (SegreSource d n r) b) = 0 := by
  have H : (sourceJet q₀ j₀ z v).comp (additionAlgebraHom d n r) =
      (TrivSqZeroExt.inlAlgHom ℂ ℂ ℂ).comp
        (MvPolynomial.aeval (R := ℂ) (fun q => sum q₀ z q)) := by
    apply MvPolynomial.algHom_ext
    intro q
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X]
    change pivotJet z v (pivotSourceHom q₀ j₀
      (additionAlgebraHom d n r (MvPolynomial.X q))) = TrivSqZeroExt.inl (sum q₀ z q)
    rw [pivotSourceHom_addition]
    apply TrivSqZeroExt.ext
    · simp only [pivotJet_fst, eval_sumPolynomial, TrivSqZeroExt.fst_inl]
    · exact hsum q
  intro b
  obtain ⟨p, hp⟩ := b.property
  have h := AlgHom.congr_fun H p
  change sourceDirection q₀ j₀ z v b.val = 0
  rw [← hp]
  change (sourceJet q₀ j₀ z v (additionAlgebraHom d n r p)).snd = 0
  rw [show sourceJet q₀ j₀ z v (additionAlgebraHom d n r p) =
      TrivSqZeroExt.inl ((MvPolynomial.aeval (R := ℂ) (fun q => sum q₀ z q)) p) from h]
  rfl

theorem sourceDirection_base_zero (q₀ : Fin r → TensorIndex d n) (j₀ : Fin d)
    (z v : Parameter ℂ q₀) (hv : fderiv ℂ (sum q₀) z v = 0) :
    ∀ b : AdditionImage d n r,
      sourceDirection q₀ j₀ z v (algebraMap (AdditionImage d n r) (SegreSource d n r) b) = 0 :=
  sourceDirection_base_zero_of_coordinate_jets q₀ j₀ z v
    (pivotJet_sum_zero_of_fderiv_eq_zero q₀ z v hv)

/-- Unramifiedness kills the actual direction once the actual coordinate jets
of addition vanish. The analytic derivative-to-jet bridge is proved separately. -/
theorem pivot_direction_zero_of_unramified
    (t : AdditionImage d n r)
    (hunram : _root_.TR05.localizedUnramified (SegreSource d n r) t)
    (q₀ : Fin r → TensorIndex d n) (j₀ : Fin d) (z v : Parameter ℂ q₀)
    (hz : ∀ i, z ⟨i,none⟩ ≠ 0)
    (hden : sourceCharacter q₀ j₀ z t.val ≠ 0)
    (hsum : ∀ q, (pivotJet z v (sumPolynomial ℂ q₀ q)).snd = 0) : v = 0 := by
  have hzero := point_derivation_zero_of_localized_unramified (R := AdditionImage d n r) (S := SegreSource d n r) t hunram
    (sourceCharacter q₀ j₀ z).toRingHom hden (sourceDirection q₀ j₀ z v)
    (sourceDirection_leibniz q₀ j₀ z v)
    (sourceDirection_base_zero_of_coordinate_jets q₀ j₀ z v hsum)
  apply pivotJet_direction_zero q₀ z v hz
  intro i q
  have h := hzero (segreCoordinate (i,q))
  change (pivotJet z v (pivotSourceHom q₀ j₀ (segreCoordinate (i,q)))).snd = 0 at h
  simpa only [pivotSourceHom_coordinate] using h

/-- Actual injectivity at every nonzero-amplitude pivot point whose literal
character denominator lies in a genuine unramified localization. -/
theorem fderiv_pivot_sum_injective_of_unramified
    (t : AdditionImage d n r)
    (hunram : _root_.TR05.localizedUnramified (SegreSource d n r) t)
    (q₀ : Fin r → TensorIndex d n) (j₀ : Fin d) (z : Parameter ℂ q₀)
    (hz : ∀ i, z ⟨i,none⟩ ≠ 0)
    (hden : sourceCharacter q₀ j₀ z t.val ≠ 0) :
    Function.Injective (fderiv ℂ (sum q₀) z) := by
  have hker (v : Parameter ℂ q₀) (hv : fderiv ℂ (sum q₀) z v = 0) : v = 0 := by
    exact pivot_direction_zero_of_unramified t hunram q₀ j₀ z v hz hden
      (pivotJet_sum_zero_of_fderiv_eq_zero q₀ z v hv)
  intro x y hxy
  have hzero : fderiv ℂ (sum q₀) z (x-y) = 0 := by rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hker (x-y) hzero)

/-- Actual original genericity supplies a genuine nonzero unramified base
localization, before any analytic or geometric conclusion is extracted. -/
theorem exists_unramified_addition_denominator (hd : 0 < d)
    (hgeneric : GenericComplexIdentifiable d n r) :
    ∃ t : AdditionImage d n r, t ≠ 0 ∧
      _root_.TR05.localizedUnramified (SegreSource d n r) t := by
  let S := SegreSource d n r
  let R := AdditionImage d n r
  let : Algebra.FiniteType ℂ S := (segre_algebra_structure d n r).2
  let : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType ℂ R S
  obtain ⟨p, ⟨A,hA,hp⟩, hident⟩ := hgeneric
  have hqf := (addition_finite_localization d n r hd ⟨A,hA,hident A hA hp⟩).1
  obtain ⟨t,ht,hu⟩ := generic_unramified_localization R S Subtype.val_injective hqf
  exact ⟨t,ht,hu⟩

/-- The original nonvacuous generic complex identifiability supplies an actual
nonzero denominator with injective pivot-addition derivatives on its good set. -/
theorem exists_unramified_derivative_denominator (hd : 0 < d)
    (hgeneric : GenericComplexIdentifiable d n r) :
    ∃ t : AdditionImage d n r, t ≠ 0 ∧
      ∀ (q₀ : Fin r → TensorIndex d n) (j₀ : Fin d) (z : Parameter ℂ q₀),
        (∀ i, z ⟨i,none⟩ ≠ 0) → sourceCharacter q₀ j₀ z t.val ≠ 0 →
        Function.Injective (fderiv ℂ (sum q₀) z) := by
  obtain ⟨t,ht,hu⟩ := exists_unramified_addition_denominator hd hgeneric
  refine ⟨t,ht,?_⟩
  intro q₀ j₀ z hz hden
  exact fderiv_pivot_sum_injective_of_unramified t hu q₀ j₀ z hz hden

end NLA.Proofs.TR06.UnramifiedDifferential

end
end

-- NLA.TR06.SegreNonzero
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants

Department of Computing and Mathematical Sciences, California Institute of
Technology. Original TR-06 mathematical proof: Matthew J. Colbrook.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace NLA.TR06.Segre
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- A purely algebraic existence principle, also for an empty variable type. -/
theorem exists_eval_ne_zero {σ : Type*} (p : MvPolynomial σ ℂ) (hp : p ≠ 0) :
    ∃ x : σ → ℂ, MvPolynomial.eval x p ≠ 0 := by
  by_contra! h
  apply hp
  apply MvPolynomial.funext
  intro x
  simpa only [map_zero] using h x

/-- The real subfield is polynomially dense in complex coordinate space.
This proves existence only and uses no measure or dimension argument. -/
theorem exists_real_eval_ne_zero {σ : Type*} (p : MvPolynomial σ ℂ) (hp : p ≠ 0) :
    ∃ x : σ → ℝ, MvPolynomial.eval (fun i => (x i : ℂ)) p ≠ 0 := by
  by_contra! h
  apply hp
  have hrange : (Set.range (Complex.ofReal : ℝ → ℂ)).Infinite :=
    Set.infinite_range_of_injective Complex.ofReal_injective
  apply MvPolynomial.funext_set (fun _ : σ => Set.range (Complex.ofReal : ℝ → ℂ))
    (fun _ => hrange)
  intro x hx
  choose y hy using fun i => hx i (Set.mem_univ i)
  have hxy : x = fun i => (y i : ℂ) := funext (fun i => (hy i).symm)
  rw [hxy, h y, map_zero]

/-- Redundant factors below are used only to exhibit a nonzero evaluation.
All later measure arguments use the exact-dimensional Parameter type. -/
abbrev RawCoordinate (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :=
  (_i : Fin r) × (j : Fin d) × Fin (n j)

def rawFactors (x : RawCoordinate d n r → ℂ) (i : Fin r) (j : Fin d)
    (v : Fin (n j)) : ℂ := x ⟨i, j, v⟩

def rawSumPolynomial (q : TensorIndex d n) : MvPolynomial (RawCoordinate d n r) ℂ :=
  ∑ i : Fin r, ∏ j : Fin d, MvPolynomial.X ⟨i, j, q j⟩

def rawPullback (p : MvPolynomial (TensorIndex d n) ℂ) :
    MvPolynomial (RawCoordinate d n r) ℂ := MvPolynomial.bind₁ rawSumPolynomial p

def rawPivotsPolynomial (q₀ : Fin r → TensorIndex d n) :
    MvPolynomial (RawCoordinate d n r) ℂ :=
  ∏ i : Fin r, ∏ j : Fin d, MvPolynomial.X ⟨i, j, q₀ i j⟩

@[simp] theorem eval_rawSumPolynomial (x : RawCoordinate d n r → ℂ)
    (q : TensorIndex d n) :
    MvPolynomial.eval x (rawSumPolynomial (r := r) q) =
      (∑ i : Fin r, pureTensor (rawFactors x i)) q := by
  simp [rawSumPolynomial, pureTensor, rawFactors]

@[simp] theorem eval_rawPullback (x : RawCoordinate d n r → ℂ)
    (p : MvPolynomial (TensorIndex d n) ℂ) :
    MvPolynomial.eval x (rawPullback (r := r) p) =
      MvPolynomial.eval (fun q => (∑ i, pureTensor (rawFactors x i)) q) p := by
  change MvPolynomial.eval₂Hom (RingHom.id ℂ) x (MvPolynomial.bind₁ rawSumPolynomial p) = _
  rw [MvPolynomial.eval₂Hom_bind₁]
  change MvPolynomial.eval (fun q => MvPolynomial.eval x (rawSumPolynomial q)) p = _
  simp only [eval_rawSumPolynomial]

theorem rawPivotsPolynomial_ne_zero (q₀ : Fin r → TensorIndex d n) :
    rawPivotsPolynomial q₀ ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  exact MvPolynomial.X_ne_zero _

theorem amplitudesPolynomial_ne_zero (q₀ : Fin r → TensorIndex d n) :
    amplitudesPolynomial ℂ q₀ ≠ 0 := by
  classical
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => MvPolynomial.X_ne_zero _)

/-- Every prescribed Segre pivot pattern has a nonzero polynomial pullback
whenever p is nonzero at one actual complex decomposition. -/
theorem pullback_ne_zero_of_decomposition (q₀ : Fin r → TensorIndex d n)
    (p : MvPolynomial (TensorIndex d n) ℂ) (A : Tensor ℂ d n)
    (a : Fin r → Tensor ℂ d n) (ha : Decomposes a A)
    (hp : MvPolynomial.eval (fun q => A q) p ≠ 0) : pullback q₀ p ≠ 0 := by
  classical
  choose u hu using fun i => (ha.1 i).2
  let w : RawCoordinate d n r → ℂ := fun t => u t.1 t.2.1 t.2.2
  have hraw : rawPullback (r := r) p ≠ 0 := by
    intro hzero
    have hval : MvPolynomial.eval w (rawPullback (r := r) p) =
        MvPolynomial.eval (fun q => A q) p := by
      rw [eval_rawPullback]
      change MvPolynomial.eval (fun q => (∑ i, pureTensor (u i)) q) p = _
      simp_rw [hu]
      rw [ha.2]
    apply hp
    rw [← hval, hzero, map_zero]
  obtain ⟨x, hx⟩ := exists_eval_ne_zero
    (rawPivotsPolynomial q₀ * rawPullback (r := r) p)
    (mul_ne_zero (rawPivotsPolynomial_ne_zero q₀) hraw)
  rw [map_mul] at hx
  have hxP := (mul_ne_zero_iff.mp hx).1
  have hxR := (mul_ne_zero_iff.mp hx).2
  let b : Fin r → Tensor ℂ d n := fun i => pureTensor (rawFactors x i)
  have hbPivot (i : Fin r) : b i (q₀ i) ≠ 0 := by
    have hprod : (∏ i : Fin r, ∏ j : Fin d, x ⟨i, j, q₀ i j⟩) ≠ 0 := by
      simpa [rawPivotsPolynomial] using hxP
    exact (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
  have hb (i : Fin r) : RankOne (b i) := by
    refine ⟨?_, rawFactors x i, rfl⟩
    intro hzero
    have hz := congrArg (fun B : Tensor ℂ d n => B (q₀ i)) hzero
    exact hbPivot i (by simpa using hz)
  obtain ⟨z, _hzamp, hz⟩ := represented_of_nonzero_pivots q₀ b hb hbPivot
  have hzP : MvPolynomial.eval (fun c => z c) (pullback q₀ p) ≠ 0 := by
    rw [eval_pullback]
    change MvPolynomial.eval (fun q => (∑ i, summands q₀ z i) q) p ≠ 0
    rw [hz]
    exact (eval_rawPullback x p) ▸ hxR
  intro hzero
  exact hzP (by rw [hzero, map_zero])

theorem nonzero_pullback_statement : NonzeroPullbackStatement := by
  intro d n r q₀ p A a ha hp
  have h := pullback_ne_zero_of_decomposition q₀ p A a ha hp
  exact ⟨h, mul_ne_zero (amplitudesPolynomial_ne_zero q₀) h⟩

/-- Scalar extension in the actual Euclidean Segre coordinates. -/
def complexParameter (q₀ : Fin r → TensorIndex d n) (z : Parameter ℝ q₀) : Parameter ℂ q₀ :=
  WithLp.toLp 2 (fun c => (z c : ℂ))

@[simp] theorem factor_complexParameter (q₀ : Fin r → TensorIndex d n)
    (z : Parameter ℝ q₀) (i : Fin r) (j : Fin d) (v : Fin (n j)) :
    factor q₀ (complexParameter q₀ z) i j v = ((factor (𝕜 := ℝ) q₀ z i j v : ℝ) : ℂ) := by
  simp only [factor]
  split_ifs <;> simp [complexParameter]

@[simp] theorem sum_complexParameter (q₀ : Fin r → TensorIndex d n)
    (z : Parameter ℝ q₀) : sum q₀ (complexParameter q₀ z) = complexify (sum q₀ z) := by
  ext q
  simp [sum, summands, pureTensor, complexify]
  simp [complexParameter]

/-- Nonzero complex pullbacks yield actual real decompositions; no assertion
of exact real rank or real identifiability is made here. -/
theorem real_witness_statement : RealWitnessStatement := by
  intro d n r hd q₀ p A a ha hp
  have hnonzero := (nonzero_pullback_statement d n r q₀ p A a ha hp).2
  obtain ⟨x, hx⟩ := exists_real_eval_ne_zero
    (amplitudesPolynomial ℂ q₀ * pullback q₀ p) hnonzero
  rw [map_mul] at hx
  have hxamp := (mul_ne_zero_iff.mp hx).1
  have hxpull := (mul_ne_zero_iff.mp hx).2
  let z : Parameter ℝ q₀ := WithLp.toLp 2 x
  have hzamp (i : Fin r) : z ⟨i, none⟩ ≠ 0 := by
    have hall : (∏ i : Fin r, (x ⟨i, none⟩ : ℂ)) ≠ 0 := by
      simpa [amplitudesPolynomial] using hxamp
    have hi := (Finset.prod_ne_zero_iff.mp hall) i (Finset.mem_univ i)
    exact Complex.ofReal_ne_zero.mp hi
  refine ⟨z, hzamp, decomposes_decoded hd q₀ z hzamp, ?_⟩
  have h := eval_pullback q₀ (complexParameter q₀ z) p
  rw [sum_complexParameter] at h
  exact h ▸ hxpull

end NLA.TR06.Segre

end
end

-- NLA.Proofs.TR06.UnramifiedDifferentialRealJet
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
The actual real pivot derivative produces the same complex algebraic jet.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
open NLA.TR06 NLA.TR06.Segre
namespace NLA.Proofs.TR06.UnramifiedDifferential

variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ} {q₀ : Fin r → TensorIndex d n}

theorem contDiff_real_pivot_polynomial (p : MvPolynomial (Coordinate q₀) ℝ)
    (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun z : Parameter ℝ q₀ => MvPolynomial.eval (fun c => z c) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using (contDiff_const : ContDiff ℝ k (fun _ : Parameter ℝ q₀ => c))
  | add p q hp hq => simpa only [MvPolynomial.eval_add] using hp.add hq
  | mul_X p c hp =>
    simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using
      hp.mul (contDiff_piLp_apply (p := 2) (i := c))

theorem differentiable_real_pivot_sum (q₀ : Fin r → TensorIndex d n) :
    Differentiable ℝ (sum (𝕜 := ℝ) q₀) := by
  apply (differentiable_piLp (p := 2)).mpr
  intro q
  have hp := (contDiff_real_pivot_polynomial (sumPolynomial ℝ q₀ q) 1).differentiable one_ne_zero
  simpa only [eval_sumPolynomial] using hp

@[simp] theorem complexParameter_affine_line (q₀ : Fin r → TensorIndex d n)
    (z v : Parameter ℝ q₀) (t : ℝ) :
    complexParameter q₀ (z+t•v) = complexParameter q₀ z + (t : ℂ) • complexParameter q₀ v := by
  ext c
  simp [complexParameter, smul_eq_mul]

/-- Actual real derivative-kernel vectors annihilate the complex coordinate
jets after literal scalar extension; no equality of real/complex tensor ranks
is asserted or used. -/
theorem pivotJet_sum_zero_of_real_fderiv_eq_zero (q₀ : Fin r → TensorIndex d n)
    (z v : Parameter ℝ q₀) (hv : fderiv ℝ (sum q₀) z v = 0) :
    ∀ q, (pivotJet (complexParameter q₀ z) (complexParameter q₀ v)
      (sumPolynomial ℂ q₀ q)).snd = 0 := by
  have hl : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hf : HasFDerivAt (sum q₀) (fderiv ℝ (sum q₀) z) (z+(0:ℝ)•v) := by
    simpa using (differentiable_real_pivot_sum q₀ z).hasFDerivAt
  have hs := hf.comp_hasDerivAt 0 hl
  simp only [hv] at hs
  intro q
  have hq := (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : TensorIndex d n => ℝ) q).hasFDerivAt.comp_hasDerivAt 0 hs
  have hreal := hq.ofReal_comp
  have hcomplex := (hasDerivAt_pivot_polynomial_line (sumPolynomial ℂ q₀ q)
    (complexParameter q₀ z) (complexParameter q₀ v)).comp_ofReal
  have heq : (fun t : ℝ => MvPolynomial.eval
      (fun c => (complexParameter q₀ z + (t : ℂ) • complexParameter q₀ v) c)
      (sumPolynomial ℂ q₀ q)) = (fun t : ℝ => (sum q₀ (z+t•v) q : ℂ)) := by
    funext t
    rw [← complexParameter_affine_line, eval_sumPolynomial, sum_complexParameter]
    rfl
  rw [heq] at hcomplex
  simpa using hcomplex.unique hreal

end NLA.Proofs.TR06.UnramifiedDifferential

end
end

-- NLA.Proofs.TR06.UnramifiedDifferentialReal
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Actual real derivative injectivity and the retained ordered-pivot coordinate
bridge, using the genuine nonzero unramified addition denominator.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
open NLA.TR06 NLA.TR06.Segre NLA.TR06.Proposed
namespace NLA.Proofs.TR06.UnramifiedDifferential

variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- Literal flattening of amplitude and non-anchor entries into the actual
Euclidean Segre parameter space. This changes no mathematical coordinate. -/
def pivotParameterLinearEquiv (q₀ : Fin r → TensorIndex d n) :
    OrderedPivotData q₀ ≃ₗ[ℝ] Parameter ℝ q₀ where
  toFun p := WithLp.toLp 2 (fun c => c.2.elim (p c.1).1 (p c.1).2)
  invFun z := fun i => (z ⟨i,none⟩, fun t => z ⟨i,some t⟩)
  left_inv p := by funext i; apply Prod.ext <;> rfl
  right_inv z := by ext c; rcases c with ⟨i,_ | t⟩ <;> rfl
  map_add' p q := by ext c; rcases c with ⟨i,_ | t⟩ <;> rfl
  map_smul' t p := by ext c; rcases c with ⟨i,_ | s⟩ <;> rfl

/-- The flattening is an actual continuous linear equivalence between the
finite-dimensional normed spaces used by the two retained interfaces. -/
def pivotParameterEquiv (q₀ : Fin r → TensorIndex d n) :
    OrderedPivotData q₀ ≃L[ℝ] Parameter ℝ q₀ :=
  (pivotParameterLinearEquiv q₀).toContinuousLinearEquiv

@[simp] theorem pivotParameterEquiv_amplitude (q₀ : Fin r → TensorIndex d n)
    (p : OrderedPivotData q₀) (i : Fin r) : pivotParameterEquiv q₀ p ⟨i,none⟩ = (p i).1 := rfl

@[simp] theorem summands_pivotParameterEquiv (q₀ : Fin r → TensorIndex d n)
    (p : OrderedPivotData q₀) (i : Fin r) :
    summands q₀ (pivotParameterEquiv q₀ p) i = tensorFromPivotData (q₀ i) (p i) := by
  ext q
  change (p i).1 * (∏ j, factor q₀ (pivotParameterEquiv q₀ p) i j (q j)) = _
  change _ = (p i).1 * ∏ j, expandedPivotFactors (q₀ i) (p i).2 j (q j)
  congr 1

@[simp] theorem sum_pivotParameterEquiv (q₀ : Fin r → TensorIndex d n)
    (p : OrderedPivotData q₀) : sum q₀ (pivotParameterEquiv q₀ p) = pivotSum q₀ p := by
  unfold sum pivotSum
  apply Finset.sum_congr rfl
  intro i _
  exact summands_pivotParameterEquiv q₀ p i

/-- The same genuine unramified denominator controls the actual real Jacobian. -/
theorem fderiv_real_pivot_sum_injective_of_unramified
    (t : AdditionImage d n r)
    (hunram : _root_.TR05.localizedUnramified (SegreSource d n r) t)
    (q₀ : Fin r → TensorIndex d n) (j₀ : Fin d) (z : Parameter ℝ q₀)
    (hz : ∀ i, z ⟨i,none⟩ ≠ 0)
    (hden : sourceCharacter q₀ j₀ (complexParameter q₀ z) t.val ≠ 0) :
    Function.Injective (fderiv ℝ (sum q₀) z) := by
  have hker (v : Parameter ℝ q₀) (hv : fderiv ℝ (sum q₀) z v = 0) : v = 0 := by
    have hzero := pivot_direction_zero_of_unramified t hunram q₀ j₀
      (complexParameter q₀ z) (complexParameter q₀ v)
      (by intro i; change ((z ⟨i,none⟩ : ℝ) : ℂ) ≠ 0; exact_mod_cast hz i) hden
      (pivotJet_sum_zero_of_real_fderiv_eq_zero q₀ z v hv)
    ext c
    have hc := congrArg (fun w : Parameter ℂ q₀ => w c) hzero
    exact Complex.ofReal_injective hc
  intro x y hxy
  have hv : fderiv ℝ (sum q₀) z (x-y) = 0 := by rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hker (x-y) hv)

/-- Actual real ordered-pivot derivative injectivity, in precisely the
coordinate space consumed by the retained proper-immersion chart theorem. -/
theorem fderiv_ordered_pivotSum_injective_of_unramified
    (t : AdditionImage d n r)
    (hunram : _root_.TR05.localizedUnramified (SegreSource d n r) t)
    (q₀ : Fin r → TensorIndex d n) (j₀ : Fin d) (p : OrderedPivotData q₀)
    (hp : ∀ i, (p i).1 ≠ 0)
    (hden : sourceCharacter q₀ j₀ (complexParameter q₀ (pivotParameterEquiv q₀ p)) t.val ≠ 0) :
    Function.Injective (fderiv ℝ (pivotSum q₀) p) := by
  let e := pivotParameterEquiv q₀
  have h := fderiv_real_pivot_sum_injective_of_unramified t hunram q₀ j₀ (e p)
    (by simpa [e] using hp) hden
  have hc := (differentiable_real_pivot_sum q₀ (e p)).hasFDerivAt.comp p e.hasFDerivAt
  have heq : (fun p : OrderedPivotData q₀ => sum q₀ (e p)) = pivotSum q₀ := by
    funext p
    exact sum_pivotParameterEquiv q₀ p
  change HasFDerivAt (fun p : OrderedPivotData q₀ => sum q₀ (e p))
    ((fderiv ℝ (sum q₀) (e p)).comp e.toContinuousLinearMap) p at hc
  rw [heq] at hc
  rw [hc.fderiv]
  intro x y hxy
  exact e.injective (h hxy)

/-- The original generic complex hypothesis supplies an actual ambient
polynomial denominator, nonzero on the addition image, whose nonvanishing
forces injectivity of every actual real ordered-pivot addition derivative. -/
theorem exists_ambient_real_derivative_denominator (hd : 0 < d)
    (hgeneric : GenericComplexIdentifiable d n r) :
    ∃ P : MvPolynomial (TensorIndex d n) ℂ,
      additionAlgebraHom d n r P ≠ 0 ∧
      ∀ (q₀ : Fin r → TensorIndex d n) (p : OrderedPivotData q₀),
        (∀ i, (p i).1 ≠ 0) →
        MvPolynomial.eval (fun q => complexify (pivotSum q₀ p) q) P ≠ 0 →
        Function.Injective (fderiv ℝ (pivotSum q₀) p) := by
  obtain ⟨t,ht,hu⟩ := exists_unramified_addition_denominator hd hgeneric
  obtain ⟨P,hP⟩ := t.property
  change additionAlgebraHom d n r P = t.val at hP
  refine ⟨P,?_,?_⟩
  · rw [hP]
    exact fun h => ht (Subtype.ext h)
  · intro q₀ p hp hden
    let j₀ : Fin d := ⟨0,hd⟩
    apply fderiv_ordered_pivotSum_injective_of_unramified t hu q₀ j₀ p hp
    rw [← hP, sourceCharacter_addition_polynomial, sum_complexParameter,
      sum_pivotParameterEquiv]
    exact hden

end NLA.Proofs.TR06.UnramifiedDifferential

end
end

