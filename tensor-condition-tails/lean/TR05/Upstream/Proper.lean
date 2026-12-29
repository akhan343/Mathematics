import TR05.Upstream.Measure
/- Adaptation of OpenProblemsInNLA TR-06. Original notices below.
See lean/NOTICE.md for source and modifications. -/
set_option linter.all false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 2048

-- NLA.Proofs.TR06.FiniteLocalizationRelations
section

set_option autoImplicit false
noncomputable section
open Set

namespace NLA.Proofs.TR06

def awaySec {R : Type*} [CommRing R] (t : R)
    (c : Localization.Away t) : R × ℕ :=
  IsLocalization.Away.sec t c

def awayLift {R : Type*} [CommRing R] (t : R) (g : R →+* ℂ) (h : g t ≠ 0) :
    Localization.Away t →+* ℂ :=
  IsLocalization.Away.lift t (isUnit_iff_ne_zero.mpr h)

/-- Evaluation of an actual away-localized element by its actual numerator and
denominator. The representation is supplied by localization, not a new oracle. -/
def awayCoefficientValue {R : Type*} [CommRing R] (t : R)
    (c : Localization.Away t) (ψ : R →+* ℂ) : ℂ :=
  ψ (awaySec t c).1 /
    ψ t ^ (awaySec t c).2

theorem away_lift_eq_coefficientValue {R : Type*} [CommRing R] (t : R)
    (c : Localization.Away t) (ψ : R →+* ℂ) (hψ : ψ t ≠ 0) :
    (IsLocalization.Away.lift t (isUnit_iff_ne_zero.mpr hψ) :
      Localization.Away t →+* ℂ) c = awayCoefficientValue t c ψ := by
  have hs := congrArg
    (IsLocalization.Away.lift t (isUnit_iff_ne_zero.mpr hψ) :
      Localization.Away t →+* ℂ) (IsLocalization.Away.sec_spec t c)
  simp only [map_mul, IsLocalization.Away.lift_eq, map_pow] at hs
  exact (eq_div_iff (pow_ne_zero _ hψ)).mpr hs

/-- The rational coefficient function is continuous throughout the actual
nonvanishing denominator set, for any continuously evaluated base ring. -/
theorem continuousOn_awayCoefficientValue {R Y : Type*} [CommRing R]
    [TopologicalSpace Y] (t : R) (c : Localization.Away t)
    (ψ : Y → R →+* ℂ) (U : Set Y)
    (hψ : ∀ a, ContinuousOn (fun y => ψ y a) U)
    (ht : ∀ y ∈ U, ψ y t ≠ 0) :
    ContinuousOn (fun y => awayCoefficientValue t c (ψ y)) U := by
  apply (hψ (awaySec t c).1).div
    ((hψ t).pow (awaySec t c).2)
  intro y hy
  exact pow_ne_zero _ (ht y hy)

/-- Finite localization supplies genuine monic relations for every specified
source coordinate, using the canonical localized scalar action. -/
theorem finite_localization_monic_relations {R S ι : Type*}
    [CommRing R] [CommRing S] [Algebra R S] (t : R)
    [Module.Finite (Localization.Away t)
      (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t)))]
    (x : ι → S) :
    ∃ P : ι → Polynomial (Localization.Away t), ∀ i,
      (P i).Monic ∧ Polynomial.eval₂
        (algebraMap (Localization.Away t)
          (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t))))
        (algebraMap S
          (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t))) (x i))
        (P i) = 0 := by
  classical
  have H (i : ι) : ∃ p : Polynomial (Localization.Away t), p.Monic ∧
      Polynomial.eval₂
        (algebraMap (Localization.Away t)
          (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t))))
        (algebraMap S
          (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t))) (x i)) p = 0 := by
    exact IsIntegral.of_finite (Localization.Away t) _
  choose P hP hroot using H
  exact ⟨P, fun i => ⟨hP i, hroot i⟩⟩


end NLA.Proofs.TR06

end
end

-- NLA.Proofs.TR06.AdditionPolynomialValues
section

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set

namespace NLA.Proofs.TR06
open NLA.TR06.Proposed

variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- An actual ambient polynomial representing an element of the addition image
algebra. Its pullback is required to equal that element exactly. -/
def additionRepresentative (a : AdditionImage d n r) :
    MvPolynomial (NLA.TR06.TensorIndex d n) ℂ :=
  Classical.choose a.property

theorem additionRepresentative_spec (a : AdditionImage d n r) :
    additionAlgebraHom d n r (additionRepresentative a) = a.val :=
  Classical.choose_spec a.property

/-- Total ambient evaluation, including points outside the addition image. -/
def additionBaseValue (a : AdditionImage d n r) (A : NLA.TR06.Tensor ℂ d n) : ℂ :=
  MvPolynomial.eval (fun q => A q) (additionRepresentative a)

theorem continuous_additionBaseValue (a : AdditionImage d n r) :
    Continuous (additionBaseValue a) := by
  exact (MvPolynomial.continuous_eval _).comp (PiLp.continuous_ofLp 2 _)

/-- On every actual complete character tuple, the total ambient evaluation is
the genuine algebra evaluation. All zero summands are retained. -/
theorem additionBaseValue_characterTuple (a : AdditionImage d n r)
    (f : SegreSource d n r →ₐ[ℂ] ℂ) :
    additionBaseValue a (∑ i, characterTuple f i) = f a.val := by
  have h := DFunLike.congr_fun (character_comp_addition f) (additionRepresentative a)
  simpa only [additionBaseValue, AlgHom.comp_apply, additionRepresentative_spec, MvPolynomial.aeval_eq_eval]
    using h.symm

end NLA.Proofs.TR06

end
end

-- NLA.Proofs.TR06.LocalizedCharacterRelations
section

set_option autoImplicit false
noncomputable section

namespace NLA.Proofs.TR06

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The actual character extended to the canonical source localization. -/
def localizedSourceCharacter (t : R) (φ : S →+* ℂ)
    (ht : φ (algebraMap R S t) ≠ 0) :
    Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t)) →+* ℂ := by
  letI : IsLocalization.Away (algebraMap R S t)
      (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t))) := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using
      (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid S (Submonoid.powers t))
        (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t))))
  exact IsLocalization.Away.lift (algebraMap R S t) (isUnit_iff_ne_zero.mpr ht)

theorem localizedSourceCharacter_algebraMap (t : R) (φ : S →+* ℂ)
    (ht : φ (algebraMap R S t) ≠ 0) (s : S) :
    localizedSourceCharacter t φ ht
      (algebraMap S (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t))) s) = φ s := by
  let : IsLocalization.Away (algebraMap R S t)
      (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t))) := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using
      (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid S (Submonoid.powers t))
        (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t))))
  exact IsLocalization.Away.lift_eq (algebraMap R S t) _ s

/-- The extended source character restricts to the exact extended base
character, for the canonical localized scalar action. -/
theorem localizedSourceCharacter_comp_base (t : R) (φ : S →+* ℂ)
    (ht : φ (algebraMap R S t) ≠ 0) :
    (localizedSourceCharacter t φ ht).comp
        (algebraMap (Localization.Away t)
          (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t)))) =
      (IsLocalization.Away.lift (g := φ.comp (algebraMap R S)) t (isUnit_iff_ne_zero.mpr ht) :
        Localization.Away t →+* ℂ) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers t)
  ext a
  change localizedSourceCharacter t φ ht
    (algebraMap (Localization.Away t)
      (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t)))
      (algebraMap R (Localization.Away t) a)) = _
  have h : algebraMap (Localization.Away t)
      (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t)))
      (algebraMap R (Localization.Away t) a) =
      algebraMap S (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t)))
        (algebraMap R S a) := by
    rw [← IsScalarTower.algebraMap_apply R (Localization.Away t),
      ← IsScalarTower.algebraMap_apply R S]
  rw [h, localizedSourceCharacter_algebraMap, RingHom.comp_apply, IsLocalization.Away.lift_eq]
  rfl

/-- Every actual character transports a genuine localized monic relation to
an actual scalar polynomial root. No finiteness or rank conclusion is assumed. -/
theorem localized_relation_isRoot (t : R) (x : S)
    (p : Polynomial (Localization.Away t))
    (hroot : Polynomial.eval₂
      (algebraMap (Localization.Away t)
        (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t))))
      (algebraMap S
        (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t))) x) p = 0)
    (φ : S →+* ℂ) (ht : φ (algebraMap R S t) ≠ 0) :
    (p.map (IsLocalization.Away.lift (g := φ.comp (algebraMap R S)) t (isUnit_iff_ne_zero.mpr ht) :
      Localization.Away t →+* ℂ)).IsRoot (φ x) := by
  have h := congrArg (localizedSourceCharacter t φ ht) hroot
  rw [Polynomial.hom_eval₂, localizedSourceCharacter_comp_base,
    localizedSourceCharacter_algebraMap, map_zero] at h
  simpa only [Polynomial.IsRoot.def, Polynomial.eval_map] using h


end NLA.Proofs.TR06

end
end

-- NLA.Proofs.TR06.MonicCoefficientFamily
section

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set

namespace NLA.Proofs.TR06

/-- Total monic family from lower coefficient functions. Fixing the leading
coefficient to one avoids imposing algebraic-image relations off that image. -/
def monicCoefficientPolynomial (N : ℕ) (c : ℕ → ℂ) : Polynomial ℂ :=
  Polynomial.X ^ N + ∑ j ∈ Finset.range N, Polynomial.C (c j) * Polynomial.X ^ j

theorem monicCoefficientPolynomial_coeff (N : ℕ) (c : ℕ → ℂ) (j : ℕ) :
    (monicCoefficientPolynomial N c).coeff j =
      (if j = N then 1 else 0) + (if j < N then c j else 0) := by
  classical
  simp [monicCoefficientPolynomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    eq_comm]

theorem monicCoefficientPolynomial_natDegree_le (N : ℕ) (c : ℕ → ℂ) :
    (monicCoefficientPolynomial N c).natDegree ≤ N := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [monicCoefficientPolynomial_coeff]
  simp [ne_of_gt hj, not_lt.mpr (le_of_lt hj)]

theorem monicCoefficientPolynomial_monic (N : ℕ) (c : ℕ → ℂ) :
    (monicCoefficientPolynomial N c).Monic := by
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one N
    (monicCoefficientPolynomial_natDegree_le N c)
  simp [monicCoefficientPolynomial_coeff]

/-- On an actual character, reconstruction from lower coefficients agrees
exactly with mapping the original monic polynomial through that character. -/
theorem monicCoefficientPolynomial_eq_map {R : Type*} [CommRing R]
    (p : Polynomial R) (hp : p.Monic) (φ : R →+* ℂ) :
    monicCoefficientPolynomial p.natDegree (fun j => φ (p.coeff j)) = p.map φ := by
  ext j
  rw [monicCoefficientPolynomial_coeff, Polynomial.coeff_map]
  by_cases hj : j = p.natDegree
  · subst j
    simp [hp.coeff_natDegree]
  · by_cases hjlt : j < p.natDegree
    · simp [hj, hjlt]
    · have hgt : p.natDegree < j := lt_of_le_of_ne (not_lt.mp hjlt) (Ne.symm hj)
      simp [hj, hjlt, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

theorem continuousOn_monicCoefficientPolynomial_coeff {Y : Type*}
    [TopologicalSpace Y] (U : Set Y) (N : ℕ) (c : Y → ℕ → ℂ)
    (hc : ∀ j < N, ContinuousOn (fun y => c y j) U) (j : ℕ) :
    ContinuousOn (fun y => (monicCoefficientPolynomial N (c y)).coeff j) U := by
  simp only [monicCoefficientPolynomial_coeff]
  by_cases hj : j < N
  · simp only [if_pos hj]
    exact continuousOn_const.add (hc j hj)
  · simp only [if_neg hj, add_zero]
    exact continuousOn_const


end NLA.Proofs.TR06

end
end

-- NLA.Proofs.TR06.FiniteMonicProperness
section

set_option autoImplicit false
noncomputable section
open scoped NNReal
open Set

namespace NLA.Proofs.TR06

/-- The actual Cauchy root bound for a monic polynomial with bounded coefficients. -/
theorem monic_root_bound {p : Polynomial ℂ} (hp : p.Monic) {z : ℂ}
    (hz : p.IsRoot z) (M : ℝ≥0)
    (hM : ∀ j < p.natDegree, ‖p.coeff j‖₊ ≤ M) :
    ‖z‖₊ ≤ M + 1 := by
  have hsup : (Finset.range p.natDegree).sup (fun j => ‖p.coeff j‖₊) ≤ M := by
    exact Finset.sup_le fun j hj => hM j (Finset.mem_range.mp hj)
  have hb := hz.norm_lt_cauchyBound hp.ne_zero
  have hc : p.cauchyBound ≤ M + 1 := by
    simpa [Polynomial.cauchyBound, hp.leadingCoeff] using add_le_add_right hsup 1
  exact hb.le.trans hc

/-- Continuous coefficients on a compact base give a uniform bound for every
root of every polynomial in the specified finite coordinate family. This is a
support lemma; constructing the actual finite-localization monic relations is
a separate obligation. -/
theorem compact_monic_root_bound {Y ι : Type*} [TopologicalSpace Y] [Fintype ι]
    (K : Set Y) (hK : IsCompact K) (P : Y → ι → Polynomial ℂ) (N : ℕ)
    (hmonic : ∀ y ∈ K, ∀ i, (P y i).Monic)
    (hdegree : ∀ y ∈ K, ∀ i, (P y i).natDegree ≤ N)
    (hcoeff : ∀ i (j : Fin N), ContinuousOn (fun y => (P y i).coeff j) K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, ∀ i z, (P y i).IsRoot z → ‖z‖ ≤ B := by
  classical
  let g : Y → (ι × Fin N → ℂ) := fun y ij => (P y ij.1).coeff ij.2
  have hg : ContinuousOn g K := by
    apply continuousOn_pi.mpr
    intro ij
    exact hcoeff ij.1 ij.2
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  let M : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  refine ⟨M + 1, by positivity, ?_⟩
  intro y hy i z hz
  have hb := monic_root_bound (hmonic y hy i) hz M (by
    intro j hj
    have hjN : j < N := lt_of_lt_of_le hj (hdegree y hy i)
    have hcoord : ‖(P y i).coeff j‖ ≤ max C 0 :=
      (norm_le_pi_norm (g y) (i, ⟨j, hjN⟩)).trans ((hC y hy).trans (le_max_left _ _))
    exact_mod_cast hcoord)
  exact_mod_cast hb

/-- A closed source whose actual coordinates satisfy monic equations over its
image has compact complete preimages above compact bases. Zero coordinates and
all source branches are included; no cancellation-escape exclusion is assumed.
The monic relations and their continuous coefficients must be constructed
before this lemma can establish actual addition properness. -/
theorem compact_preimage_of_monic_coordinates {E Y ι : Type*}
    [TopologicalSpace E] [T2Space E] [TopologicalSpace Y] [T2Space Y] [Fintype ι]
    (e : E ≃ₜ (ι → ℂ)) (f : E → Y) (hf : Continuous f)
    (C : Set E) (hC : IsClosed C) (K : Set Y) (hK : IsCompact K)
    (P : Y → ι → Polynomial ℂ) (N : ℕ)
    (hmonic : ∀ y ∈ K, ∀ i, (P y i).Monic)
    (hdegree : ∀ y ∈ K, ∀ i, (P y i).natDegree ≤ N)
    (hcoeff : ∀ i (j : Fin N), ContinuousOn (fun y => (P y i).coeff j) K)
    (hrelations : ∀ a ∈ C, f a ∈ K → ∀ i, (P (f a) i).IsRoot (e a i)) :
    IsCompact {a | a ∈ C ∧ f a ∈ K} := by
  classical
  obtain ⟨B, _hB, hbound⟩ := compact_monic_root_bound K hK P N hmonic hdegree hcoeff
  let box : Set (ι → ℂ) := Set.pi Set.univ (fun _ => Metric.closedBall 0 B)
  have hbox : IsCompact box := by
    have heq : box = {x : ι → ℂ | ∀ i, x i ∈ Metric.closedBall 0 B} := by
      ext x
      simp only [box, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_ofPred_eq]
    rw [heq]
    exact isCompact_pi_infinite (fun _ : ι => isCompact_closedBall (0 : ℂ) B)
  have hclosed : IsClosed {a | a ∈ C ∧ f a ∈ K} := hC.inter (hK.isClosed.preimage hf)
  apply (hbox.image e.symm.continuous).of_isClosed_subset hclosed
  intro a ha
  refine ⟨e a, ?_, e.symm_apply_apply a⟩
  intro i _hi
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    hbound (f a) ha.2 i (e a i) (hrelations a ha.1 ha.2 i)


end NLA.Proofs.TR06

end
end


namespace NLA.Proofs.TR06
theorem monicLocalizedRoot {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (t : R) (x : S) (p : Polynomial (Localization.Away t)) (hm : p.Monic)
    (hroot : Polynomial.eval₂
      (algebraMap (Localization.Away t)
        (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t))))
      (algebraMap S
        (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t))) x) p = 0)
    (φ : S →+* ℂ) (ht : φ (algebraMap R S t) ≠ 0) :
    (monicCoefficientPolynomial p.natDegree (fun j =>
       awayCoefficientValue t (p.coeff j) (φ.comp (algebraMap R S)))).IsRoot (φ x) := by
  let α := awayLift t (φ.comp (algebraMap R S)) ht
  have he (j : ℕ) :
      awayCoefficientValue t (p.coeff j) (φ.comp (algebraMap R S)) = α (p.coeff j) :=
    (away_lift_eq_coefficientValue t _ _ ht).symm
  rw [funext he, monicCoefficientPolynomial_eq_map p hm α]
  exact localized_relation_isRoot t x p hroot φ ht
end NLA.Proofs.TR06

-- NLA.Proofs.TR06.AdditionProperness
section

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set

namespace NLA.Proofs.TR06
open NLA.TR06 NLA.TR06.Proposed

variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- Flatten the actual complex ordered summands into their actual coordinates. -/
def orderedComplexCoordinates : (Fin r → Tensor ℂ d n) ≃ₜ (Fin r × TensorIndex d n → ℂ) where
  toFun a iq := a iq.1 iq.2
  invFun z i := WithLp.toLp 2 (fun q => z (i, q))
  left_inv a := by funext i; ext q; rfl
  right_inv z := by funext iq; rfl
  continuous_toFun := by
    apply continuous_pi
    intro iq
    exact (PiLp.continuous_apply 2 _ iq.2).comp (continuous_apply iq.1)
  continuous_invFun := by
    apply continuous_pi
    intro i
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun q => continuous_apply (i, q))

/-- Keep the localization abstract until the compactness theorem is applied.
This avoids instance reduction through the full coordinate algebra. -/
theorem finite_monic_compact {E Y ι R S : Type*}
    [TopologicalSpace E] [T2Space E] [TopologicalSpace Y] [T2Space Y] [Fintype ι]
    [CommRing R] [CommRing S] [Algebra R S] (t : R)
    [Module.Finite (Localization.Away t)
      (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t)))]
    (x : ι → S) (e : E ≃ₜ (ι → ℂ)) (f : E → Y) (hf : Continuous f)
    (C : Set E) (hC : IsClosed C) (K : Set Y) (hK : IsCompact K)
    (b : R → Y → ℂ) (hb : ∀ z, Continuous (b z))
    (hKU : ∀ y ∈ K, b t y ≠ 0)
    (he : ∀ a ∈ C, ∃ φ : S →+* ℂ,
      (∀ l, b l (f a) = φ (algebraMap R S l)) ∧ (∀ i, φ (x i) = e a i)) :
    IsCompact {a | a ∈ C ∧ f a ∈ K} := by
  classical
  obtain ⟨p, hp⟩ := finite_localization_monic_relations t x
  let N : ℕ := Finset.univ.sup (fun i => (p i).natDegree)
  let B : Localization.Away t → Y → ℂ := fun c A =>
    b (awaySec t c).1 A / b t A ^ (awaySec t c).2
  let P : Y → ι → Polynomial ℂ := fun A i =>
    monicCoefficientPolynomial (p i).natDegree (fun j => B ((p i).coeff j) A)
  apply compact_preimage_of_monic_coordinates e f hf C hC K hK P N
  · intro A _hA i
    exact monicCoefficientPolynomial_monic _ _
  · intro A _hA i
    exact (monicCoefficientPolynomial_natDegree_le _ _).trans
      (Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i))
  · intro i j
    apply continuousOn_monicCoefficientPolynomial_coeff
    intro ℓ _hℓ
    let c := (p i).coeff ℓ
    exact (hb (awaySec t c).1).continuousOn.div
      ((hb t).continuousOn.pow (awaySec t c).2) (fun A hA => pow_ne_zero _ (hKU A hA))
  · intro a ha hsum i
    obtain ⟨φ,hφ,hx⟩ := he a ha
    have ht : φ (algebraMap R S t) ≠ 0 := (hφ t) ▸ hKU (f a) hsum
    have hr := monicLocalizedRoot t (x i) (p i) (hp i).1 (hp i).2 φ ht
    have hc (j : ℕ) : B ((p i).coeff j) (f a) =
        awayCoefficientValue t ((p i).coeff j) (φ.comp (algebraMap R S)) := by
      unfold B awayCoefficientValue
      rw [hφ,hφ]
      rfl
    unfold P
    rw [funext hc,← hx]
    exact hr

/-- Genuine finite localization of actual addition excludes cancellation
escape above every compact base off its denominator. This includes every zero
summand and every branch of the complete closed rank-one product. -/
theorem complex_addition_preimages_compact (hd : 0 < d) (t : AdditionImage d n r)
    [Module.Finite (Localization.Away t)
      (Localization (Algebra.algebraMapSubmonoid (SegreSource d n r) (Submonoid.powers t)))]
    (K : Set (Tensor ℂ d n)) (hK : IsCompact K)
    (hKU : K ⊆ {A | additionBaseValue t A ≠ 0}) :
    IsCompact {a : Fin r → Tensor ℂ d n |
      a ∈ closedRankOneProduct ℂ d n r ∧ (∑ i, a i) ∈ K} := by
  apply finite_monic_compact (R := AdditionImage d n r) (S := SegreSource d n r)
    t segreCoordinate orderedComplexCoordinates (fun a => ∑ i, a i)
    (continuous_finsetSum _ (fun i _ => continuous_apply i))
    (closedRankOneProduct ℂ d n r) (isClosed_closedRankOneProduct hd r) K hK
    additionBaseValue continuous_additionBaseValue (fun _ ha => hKU ha)
  intro a ha
  have harange : a ∈ Set.range (characterTuple (d := d) (n := n) (r := r)) := by
    rw [range_characterTuple hd]
    exact ha
  obtain ⟨φ, rfl⟩ := harange
  exact ⟨φ.toRingHom,fun l => additionBaseValue_characterTuple l φ,fun _ => rfl⟩

end NLA.Proofs.TR06

end
end

-- NLA.TR06.RegularChartDefinitions
section

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set
namespace NLA.TR06.Proposed

/-- Relative properness of actual addition on the COMPLETE closed cone product,
including every zero summand, over an ambient open good set. -/
def CompactAdditionPreimagesOn {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (U : Set (Tensor ℝ d n)) : Prop :=
  ∀ K : Set (Tensor ℝ d n), IsCompact K → K ⊆ U →
    IsCompact {a : Fin r → Tensor ℝ d n |
      a ∈ closedRankOneProduct ℝ d n r ∧ (∑ i, a i) ∈ K}

/-- Every actual length-r decomposition above U has exact rank and uniqueness.
This is an intermediate certificate premise, never a final TR-06 assumption. -/
def IdentifiableAdditionOn {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (U : Set (Tensor ℝ d n)) : Prop :=
  ∀ A ∈ U, (∃ a : Fin r → Tensor ℝ d n, Decomposes a A) →
    A ∈ identifiableRealSet d n r

/-- Properness controls all nearby decompositions in the WHOLE ordered
rank-one product. Exact rank at A rules out zero summands in limiting fibers. -/
def AdditionFiberNeighborhoodStatement : Prop :=
  ∀ (d : ℕ) (n : Fin d → ℕ) (r : ℕ) (U : Set (Tensor ℝ d n)),
    IsOpen U → CompactAdditionPreimagesOn (r := r) U →
    ∀ (A : Tensor ℝ d n), A ∈ U → ExactRank r A →
    ∀ V : Set (OrderedRankOne d n r), IsOpen V →
      (∀ a : OrderedRankOne d n r, (∑ i, a.val i) = A → a ∈ V) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ a : OrderedRankOne d n r,
        dist (∑ i, a.val i) A < ε → a ∈ V

/-- An actual Segre immersion plus complete relative properness and uniqueness
constructs a frozen smooth chart with target open in the WHOLE identifiable
set, through the specified ordered decomposition. No image-openness premise. -/
def SmoothChartOfProperImmersionStatement : Prop :=
  ∀ (d : ℕ) (n : Fin d → ℕ) (r : ℕ), 0 < d →
    ∀ (U : Set (Tensor ℝ d n)), IsOpen U →
      IdentifiableAdditionOn (r := r) U → CompactAdditionPreimagesOn (r := r) U →
    ∀ (q₀ : Fin r → TensorIndex d n) (z : OrderedPivotData q₀),
      (∀ i, (z i).1 ≠ 0) → pivotSum q₀ z ∈ U →
      Function.Injective (fderiv ℝ (pivotSum q₀) z) →
      ∃ c : SmoothDecompositionChart d n r,
        ∃ u : EuclideanSpace ℝ (Fin (expectedDimension d n r)),
          u ∈ c.chart.source ∧ (c.chart u).val = pivotSum q₀ z ∧
          c.summands u = orderedTensorFromPivotData q₀ z ∧
          ∀ v ∈ c.chart.source, (c.chart v).val ∈ U

/-- Assembly on every actual good identifiable tensor. All three intermediate
certificate hypotheses must subsequently be discharged from genericity. -/
def SmoothRegularOnProperImmersionStatement : Prop :=
  ∀ (d : ℕ) (n : Fin d → ℕ) (r : ℕ), 0 < d →
    ∀ (U : Set (Tensor ℝ d n)), IsOpen U →
      IdentifiableAdditionOn (r := r) U → CompactAdditionPreimagesOn (r := r) U →
      (∀ (q₀ : Fin r → TensorIndex d n) (z : OrderedPivotData q₀),
        (∀ i, (z i).1 ≠ 0) → pivotSum q₀ z ∈ U →
        Function.Injective (fderiv ℝ (pivotSum q₀) z)) →
      U ∩ identifiableRealSet d n r ⊆ smoothRegularSet d n r




end NLA.TR06.Proposed

end
end

-- NLA.Proofs.TR06.RealAdditionProperness
section

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set

namespace NLA.Proofs.TR06
open NLA.TR06 NLA.TR06.Proposed

variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

def complexifyLinear : Tensor ℝ d n →ₗ[ℝ] Tensor ℂ d n where
  toFun := complexify
  map_add' := complexify_add
  map_smul' c A := by ext q; simp [complexify]

theorem isClosedEmbedding_complexify :
    Topology.IsClosedEmbedding (complexify (d := d) (n := n)) := by
  change Topology.IsClosedEmbedding (complexifyLinear (d := d) (n := n))
  exact LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr complexify_injective)

def orderedComplexifyLinear : (Fin r → Tensor ℝ d n) →ₗ[ℝ] (Fin r → Tensor ℂ d n) where
  toFun a i := complexify (a i)
  map_add' a b := by funext i; exact complexify_add _ _
  map_smul' c a := by funext i; exact (complexifyLinear (d := d) (n := n)).map_smul c (a i)

theorem isClosedEmbedding_orderedComplexify :
    Topology.IsClosedEmbedding (fun a : Fin r → Tensor ℝ d n => fun i => complexify (a i)) := by
  change Topology.IsClosedEmbedding (orderedComplexifyLinear (d := d) (n := n) (r := r))
  apply LinearMap.isClosedEmbedding_of_injective
  apply LinearMap.ker_eq_bot.mpr
  intro a b hab
  funext i
  exact complexify_injective (congrFun hab i)

/-- The actual nonvanishing ambient polynomial open, restricted to real tensors. -/
def realAdditionGoodSet (t : AdditionImage d n r) : Set (Tensor ℝ d n) :=
  {A | additionBaseValue t (complexify A) ≠ 0}

theorem isOpen_realAdditionGoodSet (t : AdditionImage d n r) :
    IsOpen (realAdditionGoodSet t) :=
  isOpen_ne_fun ((continuous_additionBaseValue t).comp isClosedEmbedding_complexify.continuous)
    continuous_const

/-- Compactness for complete REAL addition preimages follows from proved
complex compactness and the actual closed real embedding. No real tensor is
silently identified with an arbitrary complex tensor. -/
theorem real_addition_preimages_compact (hd : 0 < d) (t : AdditionImage d n r)
    [Module.Finite (Localization.Away t)
      (Localization (Algebra.algebraMapSubmonoid (SegreSource d n r) (Submonoid.powers t)))] :
    CompactAdditionPreimagesOn (r := r) (realAdditionGoodSet t) := by
  intro K hK hKU
  have hKC : IsCompact (complexify '' K) := hK.image isClosedEmbedding_complexify.continuous
  have hKCU : complexify '' K ⊆ {A | additionBaseValue t A ≠ 0} := by
    rintro _ ⟨A, hA, rfl⟩
    exact hKU hA
  have hcomplex := complex_addition_preimages_compact hd t (complexify '' K) hKC hKCU
  have hpre := isClosedEmbedding_orderedComplexify.isCompact_preimage hcomplex
  have hclosed : IsClosed {a : Fin r → Tensor ℝ d n |
      a ∈ closedRankOneProduct ℝ d n r ∧ (∑ i, a i) ∈ K} :=
    (isClosed_closedRankOneProduct hd r).inter
      (hK.isClosed.preimage (continuous_finsetSum _ (fun i _ => continuous_apply i)))
  apply hpre.of_isClosed_subset hclosed
  intro a ha
  constructor
  · intro i
    rcases ha.1 i with hz | hRankOne
    · left
      change complexify (a i) = 0
      rw [hz, complexify_zero]
    · exact Or.inr (complexify_rankOne hRankOne)
  · exact ⟨∑ i, a i, ha.2, complexify_sum Finset.univ a⟩

/-- The original generic-complex identifiability hypothesis now supplies an
actual open good base on which the COMPLETE real addition map is proper. The
nonzero denominator and finite-module structure are conclusions, not oracles. -/
theorem generic_identifiability_real_addition_proper (hd : 0 < d)
    (hgen : GenericComplexIdentifiable d n r) :
    ∃ t : AdditionImage d n r, t ≠ 0 ∧ IsOpen (realAdditionGoodSet t) ∧
      CompactAdditionPreimagesOn (r := r) (realAdditionGoodSet t) := by
  rcases hgen with ⟨p, ⟨A, hArank, hpA⟩, hident⟩
  obtain ⟨_hqf, t, ht, hfinite⟩ := addition_finite_localization d n r hd
    ⟨A, hArank, hident A hArank hpA⟩
  let : Module.Finite (Localization.Away t)
      (Localization (Algebra.algebraMapSubmonoid (SegreSource d n r) (Submonoid.powers t))) := hfinite
  exact ⟨t, ht, isOpen_realAdditionGoodSet t, real_addition_preimages_compact hd t⟩

/-- The chosen ambient denominator has a genuinely nonzero pullback to the
actual integral source algebra. -/
theorem additionRepresentative_pullback_ne_zero {t : AdditionImage d n r} (ht : t ≠ 0) :
    additionAlgebraHom d n r (additionRepresentative t) ≠ 0 := by
  intro hzero
  apply ht
  apply Subtype.ext
  change t.val = 0
  rw [← additionRepresentative_spec t, hzero]

/-- Polynomial form of the genuine proper good base. The source pullback is
nonzero; homogeneity of this polynomial is not asserted or required. -/
theorem generic_identifiability_real_addition_proper_polynomial (hd : 0 < d)
    (hgen : GenericComplexIdentifiable d n r) :
    ∃ q : MvPolynomial (TensorIndex d n) ℂ,
      additionAlgebraHom d n r q ≠ 0 ∧
      IsOpen {A : Tensor ℝ d n | MvPolynomial.eval (fun k => complexify A k) q ≠ 0} ∧
      CompactAdditionPreimagesOn (r := r)
        {A : Tensor ℝ d n | MvPolynomial.eval (fun k => complexify A k) q ≠ 0} := by
  obtain ⟨t, ht, hopen, hproper⟩ := generic_identifiability_real_addition_proper hd hgen
  exact ⟨additionRepresentative t, additionRepresentative_pullback_ne_zero ht, hopen, hproper⟩



end NLA.Proofs.TR06

end
end

