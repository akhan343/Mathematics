import TR05.Upstream.Proper
/- Adaptation of OpenProblemsInNLA TR-06. Original notices below.
See lean/NOTICE.md for source and modifications. -/
set_option linter.all false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 2048

-- NLA.Proofs.TR06.FiniteLocalizedFibers
section

set_option autoImplicit false
noncomputable section
open Set

namespace NLA.Proofs.TR06
open NLA.TR06 NLA.TR06.Proposed

/-- Finite module generation bounds algebra characters without a freeness
assumption on that module. -/
theorem finite_algHom_of_finite_module (R S K : Type*)
    [CommRing R] [CommRing S] [Field K] [Algebra R S] [Algebra R K]
    [Module.Finite R S] : Finite (S →ₐ[R] K) := by
  classical
  obtain ⟨N, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := S)
  have hind := linearIndependent_algHom_toLinearMap R S K
  have hmap := hind.map' (generatorEvaluation (R := R) (K := K) g)
    (LinearMap.ker_eq_bot.mpr (generatorEvaluation_injective (R := R) (K := K) g hg))
  exact hmap.finite

/-- Every actual character fiber over a nonvanishing finite-localization
denominator is finite. The canonical localized base action is preserved. -/
theorem finite_character_fiber_of_finite_localization {R S : Type*}
    [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S] [Algebra R S]
    [IsScalarTower ℂ R S] (t : R)
    [Module.Finite (Localization.Away t)
      (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t)))]
    (χ : R →ₐ[ℂ] ℂ) (ht : χ t ≠ 0) :
    (characterFiber (S := S) χ).Finite := by
  classical
  let Rr := Localization.Away t
  let Sr := Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers t))
  let α : Rr →+* ℂ := IsLocalization.Away.lift (g := χ.toRingHom) t
    (isUnit_iff_ne_zero.mpr ht)
  let : Algebra Rr ℂ := α.toAlgebra
  have hrestrict (f : characterFiber (S := S) χ) :
      f.val.toRingHom.comp (algebraMap R S) = χ.toRingHom := by
    ext a
    exact DFunLike.congr_fun f.property a
  have hfden (f : characterFiber (S := S) χ) :
      f.val.toRingHom (algebraMap R S t) ≠ 0 := by
    have h := DFunLike.congr_fun f.property t
    exact h.symm ▸ ht
  let F : characterFiber (S := S) χ → (Sr →ₐ[Rr] ℂ) := fun f =>
    { localizedSourceCharacter t f.val.toRingHom (hfden f) with
      commutes' := fun a => by
        change localizedSourceCharacter t f.val.toRingHom (hfden f)
          (algebraMap Rr Sr a) = α a
        have h := DFunLike.congr_fun
          (localizedSourceCharacter_comp_base t f.val.toRingHom (hfden f)) a
        simpa only [RingHom.comp_apply, hrestrict f] using h }
  have hFinj : Function.Injective F := by
    intro f g hfg
    apply Subtype.ext
    ext s
    have h := DFunLike.congr_fun hfg (algebraMap S Sr s)
    change localizedSourceCharacter t f.val.toRingHom (hfden f) (algebraMap S Sr s) =
      localizedSourceCharacter t g.val.toRingHom (hfden g) (algebraMap S Sr s) at h
    calc
      f.val s = localizedSourceCharacter t f.val.toRingHom (hfden f) (algebraMap S Sr s) :=
        (localizedSourceCharacter_algebraMap t f.val.toRingHom (hfden f) s).symm
      _ = localizedSourceCharacter t g.val.toRingHom (hfden g) (algebraMap S Sr s) := h
      _ = g.val s := localizedSourceCharacter_algebraMap t g.val.toRingHom (hfden g) s
  let : Finite (Sr →ₐ[Rr] ℂ) := finite_algHom_of_finite_module Rr Sr ℂ
  let : Finite (characterFiber (S := S) χ) := Finite.of_injective F hFinj
  exact Set.toFinite _


end NLA.Proofs.TR06

end
end

-- NLA.TR06.FiniteFiberExactnessBoundary
section
/-
Pre-proof boundary only. No theorem asserting these propositions is declared.
Formalization: George Stepaniants, Department of Computing and Mathematical
Sciences, California Institute of Technology.
Original TR-06 mathematical proof attribution: Matthew J. Colbrook.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace NLA.TR06.FiniteFiber

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {n : Fin d → ℕ} {r m : ℕ}

/-- Split the first actual summand, retain the other summands, and pad with zero.
The family is defined even without the length inequality; membership is claimed
below only when there is room for all m + 1 displayed summands. -/
def splitTuple (hm : 0 < m) (a : Fin m → Tensor 𝕜 d n) (t : 𝕜) :
    Fin r → Tensor 𝕜 d n := fun i =>
  if i.val = 0 then t • a ⟨0, hm⟩
  else if i.val = 1 then (1 - t) • a ⟨0, hm⟩
  else if h : i.val - 1 < m then a ⟨i.val - 1, h⟩
  else 0

/-- A cancelling pair of actual tensor summands, padded with zeros. -/
def cancelTuple (B : Tensor 𝕜 d n) (t : 𝕜) : Fin r → Tensor 𝕜 d n := fun i =>
  if i.val = 0 then t • B else if i.val = 1 then -(t • B) else 0

/-- The all-ones pure tensor; positive mode sizes provide an actual entry. -/
def unitTensor (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (n : Fin d → ℕ) : Tensor 𝕜 d n :=
  pureTensor (fun _ _ => 1)

/-- Nonempty complete fibers give an actual decomposition of length at most r,
without any positivity, identifiability, or finiteness assumption. -/
def RankBoundStatement : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (n : Fin d → ℕ) (r : ℕ)
    (A : Tensor 𝕜 d n),
    (closedAdditionFiber r A).Nonempty →
    ∃ m : ℕ, m ≤ r ∧ ∃ a : Fin m → Tensor 𝕜 d n, Decomposes a A

/-- Every positive shorter decomposition supplies a scalar-indexed injective
family in the full length-r fiber. No nonzero entries are excluded from it. -/
def SplitFamilyStatement : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (n : Fin d → ℕ) (r m : ℕ)
    (_hd : 0 < d) (hm : 0 < m), m < r →
    ∀ (A : Tensor 𝕜 d n) (a : Fin m → Tensor 𝕜 d n), Decomposes a A →
      Function.Injective (splitTuple (r := r) hm a) ∧
      ∀ t : 𝕜, splitTuple (r := r) hm a t ∈ closedAdditionFiber r A

/-- Positive mode sizes make the displayed pure tensor genuinely nonzero;
this statement also includes the empty mode set d = 0. -/
def UnitTensorStatement : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (n : Fin d → ℕ),
    (∀ j, 0 < n j) → RankOne (unitTensor 𝕜 d n)

/-- With two available positions, any genuine rank-one tensor gives infinitely
many distinct cancelling tuples in the complete fiber over zero. -/
def CancelFamilyStatement : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (n : Fin d → ℕ) (r : ℕ),
    0 < d → 2 ≤ r → ∀ B : Tensor 𝕜 d n, RankOne B →
      Function.Injective (cancelTuple (r := r) B) ∧
      ∀ t : 𝕜, cancelTuple (r := r) B t ∈ closedAdditionFiber r (0 : Tensor 𝕜 d n)

/-- Any shorter decomposition, including the empty decomposition of zero,
forces the full closed-product fiber to be genuinely infinite as a set. -/
def ShorterInfiniteStatement : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (n : Fin d → ℕ) (r : ℕ),
    0 < d → (∀ j, 0 < n j) → 2 ≤ r →
    ∀ (A : Tensor 𝕜 d n) (m : ℕ), m < r →
      (∃ a : Fin m → Tensor 𝕜 d n, Decomposes a A) →
      (closedAdditionFiber r A).Infinite

/-- Finite NONEMPTY complete fibers force exact rank under the stated format
conditions. No identifiability or Nat.card hypothesis is used. -/
def ExactRankStatement : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (n : Fin d → ℕ) (r : ℕ),
    0 < d → (∀ j, 0 < n j) → 2 ≤ r →
    ∀ A : Tensor 𝕜 d n,
      (closedAdditionFiber r A).Finite → (closedAdditionFiber r A).Nonempty →
      ExactRank r A







end NLA.TR06.FiniteFiber

end
end

-- NLA.TR06.FiniteFiberExactness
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
open Set
namespace NLA.TR06.FiniteFiber
variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {n : Fin d → ℕ} {r m : ℕ}

theorem rank_bound_statement : RankBoundStatement := by
  intro 𝕜 _ d n r A ⟨a, ha⟩
  obtain ⟨m, hm, _, b, hb⟩ := exists_decomposes_remove_zeros a ha.1
  exact ⟨m, hm, b, ha.2 ▸ hb⟩

/-- Scalar absorption uses an actual mode; zero scalar values are retained. -/
theorem rankAtMostOne_smul (hd : 0 < d) {B : Tensor 𝕜 d n} (hB : RankOne B) (t : 𝕜) :
    rankAtMostOne (t • B) := by
  by_cases h : t • B = 0
  · exact Or.inl h
  · obtain ⟨u, hu⟩ := hB.2
    refine Or.inr ⟨h, Function.update u ⟨0, hd⟩ (fun v => t * u ⟨0, hd⟩ v), ?_⟩
    rw [Segre.pureTensor_smul_mode, hu]

theorem unit_tensor_statement : UnitTensorStatement := by
  intro 𝕜 _ d n hn
  refine ⟨?_, (fun _ _ => 1), rfl⟩
  intro h
  have he := congrArg (fun A : Tensor 𝕜 d n => A (fun j => ⟨0, hn j⟩)) h
  simp [unitTensor, pureTensor] at he

theorem splitTuple_injective (hm : 0 < m) (hmr : m < r)
    (a : Fin m → Tensor 𝕜 d n) (ha : RankOne (a ⟨0, hm⟩)) :
    Function.Injective (splitTuple (r := r) hm a) := by
  intro s t hst
  have hr : 0 < r := lt_trans hm hmr
  have he := congrArg (fun b : Fin r → Tensor 𝕜 d n => b ⟨0, hr⟩) hst
  have he' : s • a ⟨0, hm⟩ = t • a ⟨0, hm⟩ := by simpa [splitTuple] using he
  exact (smul_left_injective 𝕜 ha.1) he'

theorem sum_splitTuple (hm : 0 < m) (hmr : m < r)
    (a : Fin m → Tensor 𝕜 d n) (t : 𝕜) :
    ∑ i : Fin r, splitTuple hm a t i = ∑ i : Fin m, a i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hmr)
  rw [Fin.sum_univ_add]
  have htail : (∑ i : Fin k, splitTuple hm a t (Fin.natAdd (m + 2) i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [splitTuple, Fin.val_natAdd]
    split_ifs <;> try omega
    rfl
  rw [htail, add_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hhead : splitTuple hm a t (Fin.castAdd k (0 : Fin (m + 2))) = t • a 0 := by simp [splitTuple]
  have hnext : splitTuple hm a t (Fin.castAdd k (Fin.succ (0 : Fin (m + 1)))) = (1 - t) • a 0 := by
    simp [splitTuple]
  rw [hhead, hnext]
  have hrest : (∑ i : Fin m, splitTuple hm a t (Fin.castAdd k i.succ.succ)) =
      ∑ i : Fin m, a i.succ := by
    apply Finset.sum_congr rfl
    intro i _
    simp [splitTuple, show i.val + 1 < m + 1 by omega]
    rfl
  rw [hrest, ← add_assoc, ← add_smul, show t + (1 - t) = 1 by ring, one_smul,
    Fin.sum_univ_succ]


theorem split_family_statement : SplitFamilyStatement := by
  intro 𝕜 _ d n r m hd hm hmr A a ha
  refine ⟨splitTuple_injective hm hmr a (ha.1 _), fun t => ?_⟩
  refine ⟨fun i => ?_, (sum_splitTuple hm hmr a t).trans ha.2⟩
  simp only [splitTuple]
  split_ifs
  · exact rankAtMostOne_smul hd (ha.1 _) t
  · exact rankAtMostOne_smul hd (ha.1 _) (1 - t)
  · exact Or.inr (ha.1 _)
  · exact Or.inl rfl

theorem cancelTuple_injective (hr : 2 ≤ r) (B : Tensor 𝕜 d n) (hB : B ≠ 0) :
    Function.Injective (cancelTuple (r := r) B) := by
  intro s t hst
  have hr0 : 0 < r := by omega
  have he := congrArg (fun b : Fin r → Tensor 𝕜 d n => b ⟨0, hr0⟩) hst
  have he' : s • B = t • B := by simpa [cancelTuple] using he
  exact (smul_left_injective 𝕜 hB) he'

theorem sum_cancelTuple (hr : 2 ≤ r) (B : Tensor 𝕜 d n) (t : 𝕜) :
    ∑ i : Fin r, cancelTuple B t i = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Fin.sum_univ_add]
  have htail : (∑ i : Fin k, cancelTuple B t (Fin.natAdd 2 i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [cancelTuple, show ¬ 2 + i.val = 1 by omega]
  rw [htail, add_zero]
  simp [Fin.sum_univ_succ, cancelTuple]

theorem cancel_family_statement : CancelFamilyStatement := by
  intro 𝕜 _ d n r hd hr B hB
  refine ⟨cancelTuple_injective hr B hB.1, fun t => ?_⟩
  refine ⟨fun i => ?_, sum_cancelTuple hr B t⟩
  simp only [cancelTuple]
  split_ifs
  · exact rankAtMostOne_smul hd hB t
  · simpa only [neg_smul] using rankAtMostOne_smul hd hB (-t)
  · exact Or.inl rfl

theorem shorter_infinite_statement : ShorterInfiniteStatement := by
  intro 𝕜 _ d n r hd hn hr A m hmr ⟨a, ha⟩
  by_cases hm : 0 < m
  · obtain ⟨hinj, hmem⟩ := split_family_statement 𝕜 d n r m hd hm hmr A a ha
    exact (Set.infinite_range_of_injective hinj).mono (by
      rintro _ ⟨t, rfl⟩
      exact hmem t)
  · have hm0 : m = 0 := by omega
    subst m
    have hA : A = 0 := by simpa using ha.2.symm
    subst A
    obtain ⟨hinj, hmem⟩ := cancel_family_statement 𝕜 d n r hd hr
      (unitTensor 𝕜 d n) (unit_tensor_statement 𝕜 d n hn)
    exact (Set.infinite_range_of_injective hinj).mono (by
      rintro _ ⟨t, rfl⟩
      exact hmem t)

theorem exact_rank_statement : ExactRankStatement := by
  intro 𝕜 _ d n r hd hn hr A hfinite hnonempty
  obtain ⟨m, hm, a, ha⟩ := rank_bound_statement 𝕜 d n r A hnonempty
  have hnotlt : ¬ m < r := by
    intro hlt
    exact hfinite.not_infinite (shorter_infinite_statement 𝕜 d n r hd hn hr A m hlt ⟨a, ha⟩)
  have heq : m = r := by omega
  subst m
  refine ⟨⟨a, ha⟩, fun m hmr hdec => ?_⟩
  exact hfinite.not_infinite (shorter_infinite_statement 𝕜 d n r hd hn hr A m hmr hdec)

end NLA.TR06.FiniteFiber

end
end

-- NLA.Proofs.TR06.AdditionFiniteFibers
section

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set

namespace NLA.Proofs.TR06
open NLA.TR06 NLA.TR06.Proposed

variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- Finiteness concerns the COMPLETE actual complex fiber, retaining zero
summands. It is derived from finite localization and actual character tuples. -/
theorem closed_addition_fiber_finite (hd : 0 < d) (t : AdditionImage d n r)
    [Module.Finite (Localization.Away t)
      (Localization (Algebra.algebraMapSubmonoid (SegreSource d n r) (Submonoid.powers t)))]
    (A : Tensor ℂ d n) (hA : additionBaseValue t A ≠ 0) :
    (closedAdditionFiber r A).Finite := by
  classical
  by_cases hnon : (closedAdditionFiber r A).Nonempty
  · obtain ⟨a, ha⟩ := hnon
    have harange : a ∈ Set.range (characterTuple (d := d) (n := n) (r := r)) := by
      rw [range_characterTuple hd]
      exact ha.1
    obtain ⟨f, hf⟩ := harange
    let χ : AdditionImage d n r →ₐ[ℂ] ℂ := f.comp (additionAlgebraHom d n r).range.val
    have hχ : χ t ≠ 0 := by
      change f t.val ≠ 0
      rw [← additionBaseValue_characterTuple t f, hf, ha.2]
      exact hA
    have hfinite := finite_character_fiber_of_finite_localization (S := SegreSource d n r) t χ hχ
    apply (hfinite.image (characterTuple (d := d) (n := n) (r := r))).subset
    intro b hb
    have hbrange : b ∈ Set.range (characterTuple (d := d) (n := n) (r := r)) := by
      rw [range_characterTuple hd]
      exact hb.1
    obtain ⟨g, hg⟩ := hbrange
    refine ⟨g, ?_, hg⟩
    change g.comp (IsScalarTower.toAlgHom ℂ (AdditionImage d n r) (SegreSource d n r)) = χ
    ext c
    change g c.val = f c.val
    rw [← additionBaseValue_characterTuple c g, ← additionBaseValue_characterTuple c f,
      hg, hf, hb.2, ha.2]
  · rw [Set.not_nonempty_iff_eq_empty.mp hnon]
    exact Set.finite_empty

/-- A real length-r decomposition over the good base has complex exact rank r;
lower complex rank would create the retained infinite splitting/cancellation
families in the complete fiber, contradicting proved finite localization. -/
theorem complex_exactRank_on_real_good_base (hd : 0 < d) (hn : ∀ j, 0 < n j)
    (hr : 2 ≤ r) (t : AdditionImage d n r)
    [Module.Finite (Localization.Away t)
      (Localization (Algebra.algebraMapSubmonoid (SegreSource d n r) (Submonoid.powers t)))]
    (A : Tensor ℝ d n) (hA : A ∈ realAdditionGoodSet t)
    (hdec : ∃ a : Fin r → Tensor ℝ d n, Decomposes a A) :
    ExactRank r (complexify A) := by
  obtain ⟨a, ha⟩ := hdec
  have hca := complexify_decomposes ha
  apply FiniteFiber.exact_rank_statement ℂ d n r hd hn hr (complexify A)
    (closed_addition_fiber_finite hd t (complexify A) hA)
  exact ⟨fun i => complexify (a i), (fun i => Or.inr (hca.1 i)), hca.2⟩


end NLA.Proofs.TR06

end
end

-- NLA.Proofs.TR06.AdditionGoodBase
section

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set

namespace NLA.Proofs.TR06
open NLA.TR06 NLA.TR06.Proposed

variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

theorem addition_pullback_ne_zero_of_exact_rank_witness (hd : 0 < d)
    (p : MvPolynomial (TensorIndex d n) ℂ) (A : Tensor ℂ d n)
    (hArank : ExactRank r A) (hpA : MvPolynomial.eval (fun q => A q) p ≠ 0) :
    additionAlgebraHom d n r p ≠ 0 := by
  obtain ⟨a, ha⟩ := hArank.1
  have harange : a ∈ Set.range (characterTuple (d := d) (n := n) (r := r)) := by
    rw [range_characterTuple hd]
    exact fun i => Or.inr (ha.1 i)
  obtain ⟨f, hf⟩ := harange
  intro hzero
  have h := DFunLike.congr_fun (character_comp_addition f) p
  have hsum : (∑ i, characterTuple f i) = A := by rw [hf, ha.2]
  rw [AlgHom.comp_apply, hzero, map_zero, MvPolynomial.aeval_eq_eval, hsum] at h
  exact hpA h.symm

/-- A genuine polynomial good base simultaneously has complete real addition
properness and exact real rank/identifiability for every actual decomposition.
All of these are derived from the original generic-complex hypothesis. -/
theorem generic_identifiability_good_base (hd : 0 < d) (hn : ∀ j, 0 < n j)
    (hr : 2 ≤ r) (hgen : GenericComplexIdentifiable d n r) :
    ∃ q : MvPolynomial (TensorIndex d n) ℂ,
      additionAlgebraHom d n r q ≠ 0 ∧
      IsOpen {A : Tensor ℝ d n | MvPolynomial.eval (fun k => complexify A k) q ≠ 0} ∧
      IdentifiableAdditionOn (r := r)
        {A : Tensor ℝ d n | MvPolynomial.eval (fun k => complexify A k) q ≠ 0} ∧
      CompactAdditionPreimagesOn (r := r)
        {A : Tensor ℝ d n | MvPolynomial.eval (fun k => complexify A k) q ≠ 0} := by
  classical
  rcases hgen with ⟨p, ⟨A, hArank, hpA⟩, hident⟩
  obtain ⟨_hqf, t, ht, hfinite⟩ := addition_finite_localization d n r hd
    ⟨A, hArank, hident A hArank hpA⟩
  let : Module.Finite (Localization.Away t)
      (Localization (Algebra.algebraMapSubmonoid (SegreSource d n r) (Submonoid.powers t))) := hfinite
  let q := additionRepresentative t * p
  have htval : t.val ≠ 0 := by
    intro hzero
    exact ht (Subtype.ext hzero)
  have hpull : additionAlgebraHom d n r q ≠ 0 := by
    simpa only [q, map_mul, additionRepresentative_spec] using
      mul_ne_zero htval (addition_pullback_ne_zero_of_exact_rank_witness hd p A hArank hpA)
  have hU : {B : Tensor ℝ d n | MvPolynomial.eval (fun k => complexify B k) q ≠ 0} =
      realAdditionGoodSet t ∩
        {B : Tensor ℝ d n | MvPolynomial.eval (fun k => complexify B k) p ≠ 0} := by
    ext B
    simp only [q, map_mul, mul_ne_zero_iff, Set.mem_ofPred_eq, Set.mem_inter_iff,
      realAdditionGoodSet, additionBaseValue]
  have hpcont : Continuous (fun B : Tensor ℝ d n =>
      MvPolynomial.eval (fun k => complexify B k) p) :=
    (MvPolynomial.continuous_eval p).comp
      ((PiLp.continuous_ofLp 2 _).comp isClosedEmbedding_complexify.continuous)
  refine ⟨q, hpull, ?_, ?_, ?_⟩
  · rw [hU]
    exact (isOpen_realAdditionGoodSet t).inter (isOpen_ne_fun hpcont continuous_const)
  · rw [hU]
    intro B hB hdec
    have hcomplex := complex_exactRank_on_real_good_base hd hn hr t B hB.1 hdec
    exact exact_identifiable_of_complexify hdec ⟨hcomplex, hident (complexify B) hcomplex hB.2⟩
  · rw [hU]
    intro K hK hKU
    exact real_addition_preimages_compact hd t K hK (fun B hB => (hKU hB).1)


end NLA.Proofs.TR06

end
end

-- NLA.TR06.AdditionNoEscape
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
open scoped BigOperators Topology
open Set Filter
namespace NLA.TR06.Proposed

theorem addition_fiber_neighborhood : AdditionFiberNeighborhoodStatement := by
  classical
  intro d n r U hU hproper A hAU hArank V hV hfiber
  obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.mp hV
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hAU)
  let K := Metric.closedBall A (δ / 2)
  have hKU : K ⊆ U := by
    intro B hB
    apply hδU
    exact lt_of_le_of_lt (show dist B A ≤ δ / 2 from hB) (by linarith)
  let T := {a : Fin r → Tensor ℝ d n |
      a ∈ closedRankOneProduct ℝ d n r ∧ (∑ i, a i) ∈ K}
  have hT : IsCompact T := hproper K (isCompact_closedBall _ _) hKU
  let f : (Fin r → Tensor ℝ d n) → Tensor ℝ d n := fun a => ∑ i, a i
  have hf : Continuous f := continuous_finsetSum _ (fun i _ => continuous_apply i)
  have himage : IsClosed (f '' (T \ W)) := (hT.diff hW).image hf |>.isClosed
  have hnot : A ∉ f '' (T \ W) := by
    rintro ⟨a, ha, hsum⟩
    have hmem : a ∈ closedAdditionFiber r A := ⟨ha.1.1, hsum⟩
    let a' : OrderedRankOne d n r := ⟨a, rankOne_of_mem_closedAdditionFiber hArank hmem⟩
    have haV := hfiber a' hsum
    have haW : a ∈ W := by
      change a' ∈ Subtype.val ⁻¹' W
      rw [hWV]
      exact haV
    exact ha.2 haW
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp (himage.isOpen_compl.mem_nhds hnot)
  refine ⟨min ε (δ / 2), lt_min hε (by linarith), ?_⟩
  intro a ha
  have haW : a.val ∈ W := by
    by_contra houtside
    have haT : a.val ∈ T := by
      exact ⟨fun i => Or.inr (a.property i), le_of_lt (lt_of_lt_of_le ha (min_le_right _ _))⟩
    have hsumout := hεball (lt_of_lt_of_le ha (min_le_left _ _))
    exact hsumout ⟨a.val, ⟨haT, houtside⟩, rfl⟩
  rw [← hWV]
  exact haW

end NLA.TR06.Proposed

end
end

-- NLA.TR06.AdditionOpen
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
open scoped BigOperators Topology
open Set Filter
namespace NLA.TR06.Proposed
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

def permuteRankOne (σ : Equiv.Perm (Fin r)) (a : OrderedRankOne d n r) :
    OrderedRankOne d n r := ⟨fun i => a.val (σ i), fun i => a.property (σ i)⟩

lemma continuous_permuteRankOne (σ : Equiv.Perm (Fin r)) :
    Continuous (permuteRankOne (d := d) (n := n) σ) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (continuous_apply (σ i)).comp continuous_subtype_val

lemma sum_permuteRankOne (σ : Equiv.Perm (Fin r)) (a : OrderedRankOne d n r) :
    (∑ i, (permuteRankOne σ a).val i) = ∑ i, a.val i := by
  exact Equiv.sum_comp σ a.val

/-- On an ambient properness open, the image of every open ordered-decomposition
set is open relative to the entire actual identifiable locus. -/
theorem isOpen_identifiable_addition_image
    (U : Set (Tensor ℝ d n)) (hU : IsOpen U)
    (hproper : CompactAdditionPreimagesOn (r := r) U)
    (V : Set (OrderedRankOne d n r)) (hV : IsOpen V)
    (hVU : ∀ a ∈ V, (∑ i, a.val i) ∈ U) :
    IsOpen {A : identifiableRealSet d n r |
      ∃ a ∈ V, (∑ i, a.val i) = A.val} := by
  classical
  rw [isOpen_iff_mem_nhds]
  rintro A ⟨a, haV, haA⟩
  let W : Set (OrderedRankOne d n r) :=
    {b | ∃ σ : Equiv.Perm (Fin r), permuteRankOne σ b ∈ V}
  have hW : IsOpen W := by
    dsimp only [W]
    rw [Set.ofPred_exists]
    exact isOpen_iUnion (fun σ => hV.preimage (continuous_permuteRankOne σ))
  have hfiber : ∀ b : OrderedRankOne d n r, (∑ i, b.val i) = A.val → b ∈ W := by
    intro b hbA
    obtain ⟨σ, hσ⟩ := A.property.2 a.val b.val ⟨a.property, haA⟩ ⟨b.property, hbA⟩
    refine ⟨σ.symm, ?_⟩
    have heq : permuteRankOne σ.symm b = a := by
      apply Subtype.ext
      funext i
      simpa only [permuteRankOne, Equiv.apply_symm_apply] using hσ (σ.symm i)
    rw [heq]
    exact haV
  have hAU : A.val ∈ U := haA ▸ hVU a haV
  obtain ⟨ε, hε, hnear⟩ := addition_fiber_neighborhood d n r U hU hproper
    A.val hAU A.property.1 W hW hfiber
  have hnhds : {B : identifiableRealSet d n r | dist B.val A.val < ε} ∈ 𝓝 A :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds A.val hε)
  filter_upwards [hnhds] with B hB
  obtain ⟨b, hb⟩ := B.property.1.1
  let b' : OrderedRankOne d n r := ⟨b, hb.1⟩
  have hclose : dist (∑ i, b'.val i) A.val < ε := by
    change dist (∑ i, b i) A.val < ε
    rw [hb.2]
    exact hB
  obtain ⟨σ, hσ⟩ := hnear b' hclose
  exact ⟨permuteRankOne σ b', hσ, (sum_permuteRankOne σ b').trans hb.2⟩

/-- Restriction of the genuine pivot decoder to any open nonzero-amplitude
parameter set is an open embedding into the whole ordered rank-one product. -/
theorem isOpenEmbedding_pivotDecoder
    (q₀ : Fin r → TensorIndex d n) (j₀ : Fin d)
    (W : Set (OrderedPivotData q₀)) (hW : IsOpen W)
    (hWnz : ∀ p ∈ W, ∀ i, (p i).1 ≠ 0) :
    Topology.IsOpenEmbedding (fun p : W =>
      (⟨orderedTensorFromPivotData q₀ p.val,
        fun i => tensorFromPivotData_rankOne (q₀ i) j₀ (p.val i) (hWnz p.val p.property i)⟩ :
        OrderedRankOne d n r)) := by
  let V : Set (OrderedPivotData q₀) := {p | ∀ i, (p i).1 ≠ 0}
  have hsub : W ⊆ V := hWnz
  have hinc : Topology.IsOpenEmbedding (Set.inclusion hsub) :=
    Topology.IsOpenEmbedding.inclusion hsub (hW.preimage continuous_subtype_val)
  let H := orderedRankOnePivotHomeomorph q₀ j₀
  have hdec : Topology.IsOpenEmbedding (fun p : V => (H.symm p).val) :=
    (isOpen_orderedRankOnePivotSet q₀).isOpenEmbedding_subtypeVal.comp H.symm.isOpenEmbedding
  exact hdec.comp hinc

end NLA.TR06.Proposed

end
end

-- NLA.TR06.ImmersionPatch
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
open scoped Topology
open Set Filter
namespace NLA.TR06.Proposed

/-- A finite-dimensional C1 immersion is injective on a small open patch,
where its derivative stays injective. This asserts no openness of its image. -/
theorem exists_immersion_patch
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} (hf : ContDiff ℝ 1 f) {z : E}
    (hinj : Function.Injective (fderiv ℝ f z))
    {V : Set E} (hV : IsOpen V) (hzV : z ∈ V) :
    ∃ W : Set E, IsOpen W ∧ z ∈ W ∧ W ⊆ V ∧
      InjOn f W ∧ ∀ x ∈ W, Function.Injective (fderiv ℝ f x) := by
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hinj
  let g : E → E := fun x => L (f x)
  have hg : ContDiff ℝ 1 g := L.contDiff.comp hf
  have hLg : L.comp (fderiv ℝ f z) = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) := by
    ext x
    exact hL x
  have hgderiv : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) z := by
    rw [← hLg]
    exact L.hasFDerivAt.comp z ((hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt)
  let e := hg.contDiffAt.toOpenPartialHomeomorph g hgderiv one_ne_zero
  have hze : z ∈ e.source := hg.contDiffAt.mem_toOpenPartialHomeomorph_source hgderiv one_ne_zero
  let D : Set E := {x | Function.Injective (fderiv ℝ f x)}
  have hD : IsOpen D := ContinuousLinearMap.isOpen_injective.preimage (hf.continuous_fderiv one_ne_zero)
  refine ⟨e.source ∩ V ∩ D, (e.open_source.inter hV).inter hD, ⟨⟨hze, hzV⟩, hinj⟩,
    fun x hx => hx.1.2, ?_, fun x hx => hx.2⟩
  intro x hx y hy hxy
  apply e.injOn hx.1.1 hy.1.1
  exact congrArg L hxy

end NLA.TR06.Proposed

end
end

-- NLA.TR06.PivotChart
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
open scoped BigOperators Topology
open Set Filter
namespace NLA.TR06.Proposed
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- A genuine injective Segre patch over a proper identifiable open has an open
partial homeomorphism into the whole identifiable set. -/
theorem exists_pivot_open_chart
    (U : Set (Tensor ℝ d n)) (hU : IsOpen U)
    (hgood : IdentifiableAdditionOn (r := r) U)
    (hproper : CompactAdditionPreimagesOn (r := r) U)
    (q₀ : Fin r → TensorIndex d n) (j₀ : Fin d)
    (W : Set (OrderedPivotData q₀)) (hW : IsOpen W) (hne : W.Nonempty)
    (hWnz : ∀ p ∈ W, ∀ i, (p i).1 ≠ 0)
    (hWU : ∀ p ∈ W, pivotSum q₀ p ∈ U)
    (hinj : InjOn (pivotSum q₀) W) :
    ∃ e : OpenPartialHomeomorph (OrderedPivotData q₀) (identifiableRealSet d n r),
      e.source = W ∧ ∀ p ∈ W, (e p).val = pivotSum q₀ p := by
  classical
  let decoder : W → OrderedRankOne d n r := fun p =>
    ⟨orderedTensorFromPivotData q₀ p.val,
      fun i => tensorFromPivotData_rankOne (q₀ i) j₀ (p.val i) (hWnz p.val p.property i)⟩
  have hdecoder : Topology.IsOpenEmbedding decoder :=
    isOpenEmbedding_pivotDecoder q₀ j₀ W hW hWnz
  have hdecomp (p : W) : Decomposes (decoder p).val (pivotSum q₀ p.val) :=
    ⟨(decoder p).property, rfl⟩
  let f : W → identifiableRealSet d n r := fun p =>
    ⟨pivotSum q₀ p.val, hgood _ (hWU p.val p.property) ⟨(decoder p).val, hdecomp p⟩⟩
  have hfcont : Continuous f :=
    ((contDiff_pivotSum q₀ 1).continuous.comp continuous_subtype_val).subtype_mk _
  have hfinj : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    exact hinj p.property q.property (congrArg Subtype.val hpq)
  have hfopen : IsOpenMap f := by
    intro s hs
    have hdecimage : IsOpen (decoder '' s) := hdecoder.isOpenMap s hs
    have hdecU : ∀ a ∈ decoder '' s, (∑ i, a.val i) ∈ U := by
      rintro a ⟨p, hp, rfl⟩
      exact hWU p.val p.property
    have hadd := isOpen_identifiable_addition_image U hU hproper (decoder '' s) hdecimage hdecU
    convert hadd using 1
    ext A
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨decoder p, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨a, ⟨p, hp, rfl⟩, hsum⟩
      exact ⟨p, hp, Subtype.ext hsum⟩
  have hfemb : Topology.IsOpenEmbedding f :=
    (Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap).mpr ⟨hfcont, hfinj, hfopen⟩
  let : Nonempty W := hne.to_subtype
  let : Nonempty (identifiableRealSet d n r) := ⟨f (Classical.choice inferInstance)⟩
  let e₀ := hfemb.toOpenPartialHomeomorph f
  let e := e₀.lift_openEmbedding hW.isOpenEmbedding_subtypeVal
  refine ⟨e, ?_, ?_⟩
  · change Subtype.val '' (Set.univ : Set W) = W
    simp
  · intro p hp
    have heq := e₀.lift_openEmbedding_apply hW.isOpenEmbedding_subtypeVal (x := (⟨p, hp⟩ : W))
    exact congrArg Subtype.val heq

end NLA.TR06.Proposed

end
end

-- NLA.TR06.RegularChart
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
open scoped BigOperators Topology
open Set Filter
namespace NLA.TR06.Proposed
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

theorem contDiffOn_normalizedTuple
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → Fin r → Tensor ℝ d n} {S : Set E} {k : WithTop ℕ∞}
    (ha : ∀ i, ContDiffOn ℝ k (fun x => a x i) S)
    (hnz : ∀ x ∈ S, ∀ i, a x i ≠ 0) :
    ContDiffOn ℝ k (fun x => normalizedTuple (a x)) S := by
  apply (contDiffOn_piLp 2).mpr
  intro iq
  change ContDiffOn ℝ k (fun x => a x iq.1 iq.2 / ‖a x iq.1‖) S
  exact ((contDiff_piLp_apply 2 (i := iq.2)).comp_contDiffOn (ha iq.1)).div
    ((ha iq.1).norm ℝ (fun x hx => hnz x hx iq.1))
    (fun x hx => norm_ne_zero_iff.mpr (hnz x hx iq.1))

/-- Proper addition and an actual Segre immersion construct the entire frozen
smooth chart, with its full identifiable-locus topology and ordered branch. -/
theorem smooth_chart_of_proper_immersion : SmoothChartOfProperImmersionStatement := by
  classical
  intro d n r hd U hU hgood hproper q₀ z hznz hzU hzinj
  let j₀ : Fin d := ⟨0, hd⟩
  let V : Set (OrderedPivotData q₀) :=
    {p | ∀ i, (p i).1 ≠ 0} ∩ (pivotSum q₀) ⁻¹' U
  have hV : IsOpen V := (isOpen_orderedNonzeroPivotData q₀).inter
    (hU.preimage (contDiff_pivotSum q₀ 1).continuous)
  obtain ⟨W, hW, hzW, hWV, hWinj, hWderiv⟩ :=
    exists_immersion_patch (contDiff_pivotSum q₀ 1) hzinj hV ⟨hznz, hzU⟩
  have hWnz : ∀ p ∈ W, ∀ i, (p i).1 ≠ 0 := fun p hp => (hWV hp).1
  have hWU : ∀ p ∈ W, pivotSum q₀ p ∈ U := fun p hp => (hWV hp).2
  obtain ⟨e, heW, heval⟩ := exists_pivot_open_chart U hU hgood hproper q₀ j₀ W hW
    ⟨z, hzW⟩ hWnz hWU hWinj
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (expectedDimension d n r))) =
      Module.finrank ℝ (OrderedPivotData q₀) := by
    rw [finrank_euclideanSpace_fin, finrank_orderedPivotData]
  let ξ : EuclideanSpace ℝ (Fin (expectedDimension d n r)) ≃L[ℝ] OrderedPivotData q₀ :=
    ContinuousLinearEquiv.ofFinrankEq hdim
  let chart := ξ.toHomeomorph.toOpenPartialHomeomorph.trans e
  have hsource (u) : u ∈ chart.source ↔ ξ u ∈ W := by
    change (u ∈ Set.univ ∧ ξ u ∈ e.source) ↔ ξ u ∈ W
    rw [heW]
    simp
  have hinput (u) (hu : u ∈ chart.source) : (chart u).val = pivotSum q₀ (ξ u) :=
    heval (ξ u) ((hsource u).mp hu)
  let summands := fun u => orderedTensorFromPivotData q₀ (ξ u)
  have hdecomp (u) (hu : u ∈ chart.source) : Decomposes (summands u) (chart u).val := by
    refine ⟨fun i => tensorFromPivotData_rankOne (q₀ i) j₀ (ξ u i)
      (hWnz (ξ u) ((hsource u).mp hu) i), ?_⟩
    exact (hinput u hu).symm
  have hsumsm : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => summands u i) := by
    intro i
    exact contDiff_pi.mp ((contDiff_orderedTensorFromPivotData q₀ _).comp ξ.contDiff) i
  have hinputsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun u => (chart u).val) chart.source := by
    exact ((contDiff_pivotSum q₀ _).comp ξ.contDiff).contDiffOn.congr hinput
  have hinputinj : ∀ u ∈ chart.source,
      Function.Injective (fderiv ℝ (fun v => (chart v).val) u) := by
    intro u hu
    have hevent : (fun v => (chart v).val) =ᶠ[𝓝 u] (fun v => pivotSum q₀ (ξ v)) := by
      filter_upwards [chart.open_source.mem_nhds hu] with v hv using hinput v hv
    have hderiv := ((contDiff_pivotSum q₀ 1).differentiable one_ne_zero).differentiableAt (x := ξ u) |>.hasFDerivAt
    have hcderiv := (hderiv.comp u ξ.hasFDerivAt).congr_of_eventuallyEq hevent
    rw [hcderiv.fderiv]
    exact (hWderiv (ξ u) ((hsource u).mp hu)).comp ξ.injective
  let c : SmoothDecompositionChart d n r :=
    { chart := chart
      input_smooth := hinputsm
      input_injective_derivative := hinputinj
      summands := summands
      decomposes := hdecomp
      summands_smooth := fun i => (hsumsm i).contDiffOn
      output_smooth := contDiffOn_normalizedTuple (fun i => (hsumsm i).contDiffOn)
        (fun u hu i => (hdecomp u hu).1 i |>.1) }
  have hbase : ξ.symm z ∈ c.chart.source := by
    exact (hsource _).mpr (by simpa using hzW)
  refine ⟨c, ξ.symm z, hbase, ?_, ?_, ?_⟩
  · exact (hinput _ hbase).trans (by rw [ξ.apply_symm_apply])
  · change orderedTensorFromPivotData q₀ (ξ (ξ.symm z)) = _
    rw [ξ.apply_symm_apply]
  · intro v hv
    rw [show (c.chart v).val = pivotSum q₀ (ξ v) from hinput v hv]
    exact hWU (ξ v) ((hsource v).mp hv)

/-- Every actual identifiable tensor on a certified proper immersion open
belongs to the frozen smooth regular locus. -/
theorem smooth_regular_on_proper_immersion : SmoothRegularOnProperImmersionStatement := by
  classical
  intro d n r hd U hU hgood hproper himm A hA
  obtain ⟨a, ha⟩ := hA.2.1.1
  have hpiv (i : Fin r) : ∃ q : TensorIndex d n, a i q ≠ 0 := by
    by_contra h
    push Not at h
    apply (ha.1 i).1
    ext q
    exact h q
  choose q₀ hq₀ using hpiv
  let z := orderedTensorToPivotData q₀ a
  have hznz : ∀ i, (z i).1 ≠ 0 := hq₀
  have hdecode : orderedTensorFromPivotData q₀ z = a := by
    funext i
    exact tensorFromPivotData_to (q₀ i) (a i) (ha.1 i) (hq₀ i)
  have hsum : pivotSum q₀ z = A := by
    change (∑ i, orderedTensorFromPivotData q₀ z i) = A
    rw [hdecode]
    exact ha.2
  have hzU : pivotSum q₀ z ∈ U := hsum.symm ▸ hA.1
  obtain ⟨c, u, hu, hcu, _horder, _hU⟩ := smooth_chart_of_proper_immersion d n r hd U hU
    hgood hproper q₀ z hznz hzU (himm q₀ z hznz hzU)
  exact ⟨c, u, hu, hcu.trans hsum⟩

end NLA.TR06.Proposed

end
end

-- NLA.Proofs.TR06.AlgebraicLocusFullMeasure
section

/-! The original generic-identifiability hypothesis supplies actual proper,
unramified good charts, with expected-dimensional null exceptional set and an
actual real regular witness. No certificate is a final assumption. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.AlgebraicLocus
open scoped BigOperators ENNReal MeasureTheory
open MeasureTheory Set NLA.TR06 NLA.TR06.Proposed
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

theorem isOpen_real_polynomial_ne_zero (p : MvPolynomial (TensorIndex d n) ℂ) :
    IsOpen {A : Tensor ℝ d n | MvPolynomial.eval (fun q => complexify A q) p ≠ 0} := by
  apply isOpen_ne_fun _ continuous_const
  exact (MvPolynomial.continuous_eval p).comp
    (continuous_pi fun q => Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ q))

theorem generic_smooth_regular_good_polynomial (hd : 0 < d) (hn : ∀ j, 0 < n j)
    (hr : 2 ≤ r) (hgeneric : GenericComplexIdentifiable d n r) :
    ∃ P : MvPolynomial (TensorIndex d n) ℂ,
      additionAlgebraHom d n r P ≠ 0 ∧
      IsOpen {A : Tensor ℝ d n | MvPolynomial.eval (fun q => complexify A q) P ≠ 0} ∧
      IdentifiableAdditionOn (r := r)
        {A : Tensor ℝ d n | MvPolynomial.eval (fun q => complexify A q) P ≠ 0} ∧
      ({A : Tensor ℝ d n | MvPolynomial.eval (fun q => complexify A q) P ≠ 0} ∩
        identifiableRealSet d n r ⊆ smoothRegularSet d n r) := by
  obtain ⟨p,hp,hpopen,hgood,hproper⟩ := generic_identifiability_good_base hd hn hr hgeneric
  obtain ⟨j,hj,hjac⟩ := UnramifiedDifferential.exists_ambient_real_derivative_denominator hd hgeneric
  let P := p*j
  let U : Set (Tensor ℝ d n) :=
    {A | MvPolynomial.eval (fun q => complexify A q) P ≠ 0}
  have hU : U = {A | MvPolynomial.eval (fun q => complexify A q) p ≠ 0} ∩
      {A | MvPolynomial.eval (fun q => complexify A q) j ≠ 0} := by
    ext A
    simp only [U,P,map_mul,mul_ne_zero_iff,mem_ofPred_eq,mem_inter_iff]
  have hopen : IsOpen U := by
    rw [hU]
    exact hpopen.inter (isOpen_real_polynomial_ne_zero j)
  have hgoodU : IdentifiableAdditionOn (r := r) U := by
    rw [hU]
    exact fun A hA hdec => hgood A hA.1 hdec
  have hproperU : CompactAdditionPreimagesOn (r := r) U := by
    rw [hU]
    exact fun K hK hKU => hproper K hK (fun A hA => (hKU hA).1)
  refine ⟨P,by simpa only [P,map_mul] using mul_ne_zero hp hj,hopen,hgoodU,?_⟩
  apply smooth_regular_on_proper_immersion d n r hd U hopen hgoodU hproperU
  intro q₀ z hznz hzU
  exact hjac q₀ z hznz ((hU ▸ hzU).2)

theorem generic_smoothRegular_full_measure (hd : 0 < d) (hn : ∀ j, 0 < n j)
    (hr : 2 ≤ r) (hgeneric : GenericComplexIdentifiable d n r) :
    ∀ᵐ A ∂tensorVolume d n r, A ∈ smoothRegularSet d n r := by
  obtain ⟨P,hP,_hopen,_hgood,hcharts⟩ := generic_smooth_regular_good_polynomial hd hn hr hgeneric
  have hmem : ∀ᵐ A ∂tensorVolume d n r, A ∈ identifiableRealSet d n r :=
    ae_restrict_mem (measurableSet_identifiableRealSet d n r)
  filter_upwards [hmem,sampling_ae_polynomial_ne_zero P hP] with A hA hPA
  exact hcharts ⟨hPA,hA⟩

theorem generic_smoothRegular_nonempty (hd : 0 < d) (hn : ∀ j, 0 < n j)
    (hr : 2 ≤ r) (hgeneric : GenericComplexIdentifiable d n r) :
    (smoothRegularSet d n r).Nonempty := by
  obtain ⟨P,hP,_hopen,hgood,hcharts⟩ := generic_smooth_regular_good_polynomial hd hn hr hgeneric
  let q₀ : Fin r → TensorIndex d n := fun _ j => ⟨0,hn j⟩
  obtain ⟨A,a,ha,hPA⟩ := exists_real_decomposition_good hd q₀ P hP
  exact ⟨A,hcharts ⟨hPA,hgood A hPA ⟨a,ha⟩⟩⟩

end NLA.Proofs.TR06.AlgebraicLocus

end
end

-- NLA.TR06.Homogeneity
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants

Department of Computing and Mathematical Sciences, California Institute of
Technology. Original mathematical proof: Matthew J. Colbrook.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ENNReal
namespace NLA.TR06

variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- For a positive-order tensor, scalar multiplication can be absorbed into
one factor. The order condition is necessary for this factor representation. -/
theorem pureTensor_smul (hd : 0 < d) (u : (j : Fin d) → Fin (n j) → ℝ) (t : ℝ) :
    ∃ v : (j : Fin d) → Fin (n j) → ℝ, pureTensor v = t • pureTensor u := by
  let j₀ : Fin d := ⟨0, hd⟩
  refine ⟨Function.update u j₀ (t • u j₀), ?_⟩
  ext q
  change (∏ j, Function.update u j₀ (t • u j₀) j (q j)) = t * ∏ j, u j (q j)
  have heq : (∏ j ∈ Finset.univ \ {j₀}, Function.update u j₀ (t • u j₀) j (q j)) =
      ∏ j ∈ Finset.univ \ {j₀}, u j (q j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hne : j ≠ j₀ := fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_singleton.mpr h)
    rw [Function.update_of_ne hne]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j₀),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j₀)]
  rw [heq]
  simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
  ring

/-- Nonzero scaling preserves actual nonzero rank-one tensors. -/
theorem rankOne_smul (hd : 0 < d) {A : Tensor ℝ d n} (hA : RankOne A)
    {t : ℝ} (ht : t ≠ 0) : RankOne (t • A) := by
  refine ⟨smul_ne_zero ht hA.1, ?_⟩
  obtain ⟨u, rfl⟩ := hA.2
  exact pureTensor_smul hd u t

/-- Scaling every summand scales the reconstructed tensor. -/
theorem decomposes_smul (hd : 0 < d) {a : Fin r → Tensor ℝ d n} {A : Tensor ℝ d n}
    (ha : Decomposes a A) {t : ℝ} (ht : t ≠ 0) :
    Decomposes (fun i => t • a i) (t • A) := by
  exact ⟨fun i => rankOne_smul hd (ha.1 i) ht, by rw [← Finset.smul_sum, ha.2]⟩

/-- Existence of a fixed-length decomposition is invariant under nonzero scaling. -/
theorem exists_decomposes_smul_iff (hd : 0 < d) (A : Tensor ℝ d n)
    {t : ℝ} (ht : t ≠ 0) (m : ℕ) :
    (∃ a : Fin m → Tensor ℝ d n, Decomposes a (t • A)) ↔
      ∃ a : Fin m → Tensor ℝ d n, Decomposes a A := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => t⁻¹ • a i, ?_⟩
    simpa only [smul_smul, inv_mul_cancel₀ ht, one_smul] using
      decomposes_smul hd ha (inv_ne_zero ht)
  · rintro ⟨a, ha⟩
    exact ⟨fun i => t • a i, decomposes_smul hd ha ht⟩

/-- The original exact real rank, including exclusion of every shorter
nonzero-summand representation, is preserved by scaling. -/
theorem exactRank_smul_iff (hd : 0 < d) (A : Tensor ℝ d n)
    {t : ℝ} (ht : t ≠ 0) : ExactRank r (t • A) ↔ ExactRank r A := by
  simp only [ExactRank, exists_decomposes_smul_iff hd A ht]

theorem identifiable_smul (hd : 0 < d) {A : Tensor ℝ d n}
    (hA : Identifiable r A) {t : ℝ} (ht : t ≠ 0) : Identifiable r (t • A) := by
  intro a b ha hb
  have ha' : Decomposes (fun i => t⁻¹ • a i) A := by
    simpa only [smul_smul, inv_mul_cancel₀ ht, one_smul] using
      decomposes_smul hd ha (inv_ne_zero ht)
  have hb' : Decomposes (fun i => t⁻¹ • b i) A := by
    simpa only [smul_smul, inv_mul_cancel₀ ht, one_smul] using
      decomposes_smul hd hb (inv_ne_zero ht)
  obtain ⟨σ, hσ⟩ := hA _ _ ha' hb'
  refine ⟨σ, fun i => ?_⟩
  have heq := congrArg (fun x : Tensor ℝ d n => t • x) (hσ i)
  simpa only [smul_smul, mul_inv_cancel₀ ht, one_smul] using heq

theorem identifiable_smul_iff (hd : 0 < d) (A : Tensor ℝ d n)
    {t : ℝ} (ht : t ≠ 0) : Identifiable r (t • A) ↔ Identifiable r A := by
  constructor
  · intro h
    simpa only [smul_smul, inv_mul_cancel₀ ht, one_smul] using
      identifiable_smul hd h (inv_ne_zero ht)
  · exact fun h => identifiable_smul hd h ht

theorem smul_mem_identifiableRealSet_iff (hd : 0 < d) (A : Tensor ℝ d n)
    {t : ℝ} (ht : t ≠ 0) :
    t • A ∈ identifiableRealSet d n r ↔ A ∈ identifiableRealSet d n r := by
  exact and_congr (exactRank_smul_iff hd A ht) (identifiable_smul_iff hd A ht)

/-- Individual normalization removes a positive common scale exactly. -/
theorem normalizedTuple_pos_smul (a : Fin r → Tensor ℝ d n)
    {t : ℝ} (ht : 0 < t) : normalizedTuple (fun i => t • a i) = normalizedTuple a := by
  ext q
  change (t * a q.1 q.2) / ‖t • a q.1‖ = a q.1 q.2 / ‖a q.1‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  exact mul_div_mul_left _ _ ht.ne'

private theorem angularDistance_pos_smul_le (hd : 0 < d) (A B : Tensor ℝ d n)
    {t : ℝ} (ht : 0 < t) : angularDistance r (t • A) (t • B) ≤ angularDistance r A B := by
  unfold angularDistance
  refine le_iInf fun a => le_iInf fun ha => le_iInf fun b => le_iInf fun hb => ?_
  refine iInf_le_of_le (fun i => t • a i) (iInf_le_of_le
    (decomposes_smul hd ha ht.ne') (iInf_le_of_le (fun i => t • b i)
      (iInf_le_of_le (decomposes_smul hd hb ht.ne') ?_)))
  simp only [normalizedTuple_pos_smul _ ht, le_rfl]

/-- The unordered normalized output distance is invariant under a positive
common scale, with no choice of decomposition or local branch. -/
theorem angularDistance_pos_smul (hd : 0 < d) (A B : Tensor ℝ d n)
    {t : ℝ} (ht : 0 < t) : angularDistance r (t • A) (t • B) = angularDistance r A B := by
  refine le_antisymm (angularDistance_pos_smul_le hd A B ht) ?_
  simpa only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using
    angularDistance_pos_smul_le (r := r) hd (t • A) (t • B) (inv_pos.mpr ht)

/-- The local angular quotient has exactly inverse radial scaling. -/
theorem angularRatio_pos_smul (hd : 0 < d) (A B : Tensor ℝ d n)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * (angularDistance r (t • A) (t • B) / edist (t • A) (t • B)) =
      angularDistance r A B / edist A B := by
  rw [angularDistance_pos_smul hd A B ht]
  simp only [edist_dist, dist_smul₀, Real.norm_eq_abs, abs_of_pos ht,
    ENNReal.ofReal_mul ht.le]
  rw [← mul_div_assoc]
  exact ENNReal.mul_div_mul_left _ _ (ne_of_gt (ENNReal.ofReal_pos.mpr ht))
    ENNReal.ofReal_ne_top

private theorem angularSlope_pos_smul_mul_le (hd : 0 < d) (A : Tensor ℝ d n)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * angularSlope r (t • A) ≤ angularSlope r A := by
  unfold angularSlope
  refine le_iInf fun ε => le_iInf fun hε => ?_
  calc
    ENNReal.ofReal t * (⨅ (δ : ℝ) (_ : 0 < δ),
        ⨆ (B : Tensor ℝ d n) (_ : B ∈ identifiableRealSet d n r)
          (_ : B ≠ t • A) (_ : dist (t • A) B < δ),
          angularDistance r (t • A) B / edist (t • A) B) ≤
        ENNReal.ofReal t * (⨆ (B : Tensor ℝ d n) (_ : B ∈ identifiableRealSet d n r)
          (_ : B ≠ t • A) (_ : dist (t • A) B < t * ε),
          angularDistance r (t • A) B / edist (t • A) B) :=
      mul_le_mul' le_rfl (iInf_le_of_le (t * ε) (iInf_le _ (mul_pos ht hε)))
    _ ≤ ⨆ (B : Tensor ℝ d n) (_ : B ∈ identifiableRealSet d n r)
          (_ : B ≠ A) (_ : dist A B < ε), angularDistance r A B / edist A B := by
      simp only [ENNReal.mul_iSup]
      refine iSup_le fun B => iSup_le fun hB => iSup_le fun hne => iSup_le fun hdist => ?_
      let C := t⁻¹ • B
      have hBC : t • C = B := by simp [C, smul_smul, ht.ne']
      have hC : C ∈ identifiableRealSet d n r :=
        (smul_mem_identifiableRealSet_iff hd B (inv_ne_zero ht.ne')).mpr hB
      have hCA : C ≠ A := by
        intro heq
        apply hne
        rw [← hBC, heq]
      have hCdist : dist A C < ε := by
        rw [← hBC, dist_smul₀, Real.norm_eq_abs, abs_of_pos ht] at hdist
        exact (mul_lt_mul_iff_right₀ ht).mp hdist
      rw [← hBC, angularRatio_pos_smul hd A C ht]
      exact le_iSup_of_le C (le_iSup_of_le hC
        (le_iSup_of_le hCA (le_iSup_of_le hCdist le_rfl)))

/-- Exact radial homogeneity of the intrinsic angular slope, including
extended values and all exceptional points in the original definition. -/
theorem angularSlope_pos_smul (hd : 0 < d) (A : Tensor ℝ d n)
    {t : ℝ} (ht : 0 < t) :
    angularSlope r (t • A) = angularSlope r A / ENNReal.ofReal t := by
  have ht0 : ENNReal.ofReal t ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr ht)
  have hle := angularSlope_pos_smul_mul_le (r := r) hd A ht
  have hge := angularSlope_pos_smul_mul_le (r := r) hd (t • A) (inv_pos.mpr ht)
  simp only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul,
    ENNReal.ofReal_inv_of_pos ht] at hge
  have hge' := mul_le_mul' (le_refl (ENNReal.ofReal t)) hge
  rw [← mul_assoc, ENNReal.mul_inv_cancel ht0 ENNReal.ofReal_ne_top, one_mul] at hge'
  apply (ENNReal.eq_div_iff ht0 ENNReal.ofReal_ne_top).2
  exact le_antisymm hle hge'



end NLA.TR06

end
end

-- NLA.Proofs.TR06.ModelCone
section

/-! Actual measurable positive-cone structure of the smooth decomposition
chart locus, and degree minus one angular homogeneity. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.Model
open scoped BigOperators Topology ENNReal MeasureTheory
open MeasureTheory
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- Scaling the whole actual identifiable sampling space is a homeomorphism. -/
def samplingScale (hd : 0 < d) (t : ℝ) (ht : t ≠ 0) :
    NLA.TR06.identifiableRealSet d n r ≃ₜ NLA.TR06.identifiableRealSet d n r where
  toFun A := ⟨t • A.val,(NLA.TR06.smul_mem_identifiableRealSet_iff hd A.val ht).mpr A.property⟩
  invFun A := ⟨t⁻¹ • A.val,(NLA.TR06.smul_mem_identifiableRealSet_iff hd A.val
    (inv_ne_zero ht)).mpr A.property⟩
  left_inv A := by ext; simp only [smul_smul,inv_mul_cancel₀ ht,one_smul]
  right_inv A := by ext; simp only [smul_smul,mul_inv_cancel₀ ht,one_smul]
  continuous_toFun := ((continuous_const : Continuous
    (fun _ : NLA.TR06.identifiableRealSet d n r => t)).smul continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_const : Continuous
    (fun _ : NLA.TR06.identifiableRealSet d n r => t⁻¹)).smul continuous_subtype_val).subtype_mk _

theorem scaled_chart_val (hd : 0 < d) (c : NLA.TR06.SmoothDecompositionChart d n r)
    (t : ℝ) (ht : t ≠ 0) (u : EuclideanSpace ℝ (Fin (NLA.TR06.expectedDimension d n r))) :
    ((c.chart.trans (samplingScale hd t ht).toOpenPartialHomeomorph) u).val =
      t • (c.chart u).val := by
  rw [OpenPartialHomeomorph.trans_apply,Homeomorph.toOpenPartialHomeomorph_apply]
  rfl

/-- A scaled chart is an actual embedded chart in the entire identifiable
space. Its normalized output is exactly the original output for positive t. -/
def scaleSmoothChart (hd : 0 < d) (c : NLA.TR06.SmoothDecompositionChart d n r)
    (t : ℝ) (ht : 0 < t) : NLA.TR06.SmoothDecompositionChart d n r where
  chart := c.chart.trans (samplingScale hd t ht.ne').toOpenPartialHomeomorph
  input_smooth := by
    simp_rw [scaled_chart_val]
    exact (c.input_smooth.const_smul t).mono (fun _ hu => hu.1)
  input_injective_derivative := by
    intro u hu
    simp_rw [scaled_chart_val]
    have hdiff := (c.input_smooth.contDiffAt
      (c.chart.open_source.mem_nhds hu.1)).differentiableAt (by simp)
    change Function.Injective (fderiv ℝ (t • fun y => (c.chart y).val) u)
    rw [(hdiff.hasFDerivAt.const_smul t).fderiv]
    intro x y hxy
    apply c.input_injective_derivative u hu.1
    have hxy' : t • (fderiv ℝ (fun y => (c.chart y).val) u x) =
        t • (fderiv ℝ (fun y => (c.chart y).val) u y) := hxy
    have h := congrArg (fun z : NLA.TR06.Tensor ℝ d n => t⁻¹ • z) hxy'
    simpa only [smul_smul,inv_mul_cancel₀ ht.ne',one_smul] using h
  summands u i := t • c.summands u i
  decomposes u hu := by
    rw [scaled_chart_val]
    exact NLA.TR06.decomposes_smul hd (c.decomposes u hu.1) ht.ne'
  summands_smooth i := (c.summands_smooth i).const_smul t |>.mono (fun _ hu => hu.1)
  output_smooth := by
    have heq : (fun u => NLA.TR06.normalizedTuple (fun i => t • c.summands u i)) =
        (fun u => NLA.TR06.normalizedTuple (c.summands u)) :=
      funext fun u => NLA.TR06.normalizedTuple_pos_smul (c.summands u) ht
    rw [heq]
    exact c.output_smooth.mono (fun _ hu => hu.1)

theorem pos_smul_mem_smoothRegular (hd : 0 < d) (t : ℝ) (ht : 0 < t)
    (A : NLA.TR06.Tensor ℝ d n) (hA : A ∈ NLA.TR06.smoothRegularSet d n r) :
    t • A ∈ NLA.TR06.smoothRegularSet d n r := by
  obtain ⟨c,u,hu,rfl⟩ := hA
  refine ⟨scaleSmoothChart hd c t ht,u,⟨hu,Set.mem_univ _⟩,?_⟩
  exact scaled_chart_val hd c t ht.ne' u

theorem pos_smul_mem_smoothRegular_iff (hd : 0 < d) (t : ℝ) (ht : 0 < t)
    (A : NLA.TR06.Tensor ℝ d n) :
    t • A ∈ NLA.TR06.smoothRegularSet d n r ↔ A ∈ NLA.TR06.smoothRegularSet d n r := by
  constructor
  · intro h
    simpa only [smul_smul,inv_mul_cancel₀ ht.ne',one_smul] using
      pos_smul_mem_smoothRegular hd t⁻¹ (inv_pos.mpr ht) (t • A) h
  · exact pos_smul_mem_smoothRegular hd t ht A

theorem measurableSet_smoothRegular :
    MeasurableSet (NLA.TR06.smoothRegularSet d n r) :=
  NLA.TR06.measurableSet_smoothRegularSet d n r

theorem zero_not_mem_smoothRegular (hr : 0 < r) :
    (0 : NLA.TR06.Tensor ℝ d n) ∉ NLA.TR06.smoothRegularSet d n r := by
  intro h
  have hsampling := NLA.TR06.smoothRegularSet_subset_identifiable h
  apply hsampling.1.2 0 hr
  refine ⟨Fin.elim0,?_⟩
  simp [NLA.TR06.Decomposes]

theorem aemeasurable_angularSlope_smoothVolume :
    AEMeasurable (NLA.TR06.angularSlope (d := d) (n := n) r)
      ((Measure.euclideanHausdorffMeasure (NLA.TR06.expectedDimension d n r)).restrict
        (NLA.TR06.smoothRegularSet d n r)) :=
  (NLA.TR06.aemeasurable_angularSlope_regularVolume d n r).mono_measure
    (Measure.restrict_mono_set _ NLA.TR06.smoothRegularSet_subset_regularSet)

theorem angularSlope_pos_smul (hd : 0 < d) (t : ℝ) (ht : 0 < t)
    (A : NLA.TR06.Tensor ℝ d n) :
    NLA.TR06.angularSlope r (t • A) = NLA.TR06.angularSlope r A / ENNReal.ofReal t :=
  NLA.TR06.angularSlope_pos_smul hd A ht

end NLA.Proofs.TR06.Model

end
end

-- NLA.Proofs.TR06.AlgebraicLocusPositiveVolume
section

/-! Positive expected-dimensional annular Hausdorff volume, obtained from an
actual regular chart and an invertible projected derivative. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.AlgebraicLocus
open scoped BigOperators ENNReal MeasureTheory Topology
open MeasureTheory Set Filter NLA.TR06
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- An actual chart point in an open ambient set gives positive intrinsic
Hausdorff volume. The auxiliary projection uses the chart dimension, not the
ambient tensor dimension. -/
theorem chart_open_inter_volume_pos (c : SmoothDecompositionChart d n r)
    (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))) (hu : u ∈ c.chart.source)
    (U : Set (Tensor ℝ d n)) (hU : IsOpen U) (hbase : (c.chart u).val ∈ U) :
    0 < (Measure.euclideanHausdorffMeasure (expectedDimension d n r))
      (smoothRegularSet d n r ∩ U) := by
  let E := EuclideanSpace ℝ (Fin (expectedDimension d n r))
  let f : E → Tensor ℝ d n := fun y => (c.chart y).val
  have hf : ContDiffAt ℝ 1 f u := (c.input_smooth.of_le (by simp)).contDiffAt
    (c.chart.open_source.mem_nhds hu)
  obtain ⟨L,hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (c.input_injective_derivative u hu)
  let g : E → E := fun y => L (f y)
  have hg : ContDiffAt ℝ 1 g u := L.contDiff.contDiffAt.comp u hf
  have hLg : L.comp (fderiv ℝ f u) = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) := by
    apply ContinuousLinearMap.ext
    intro x
    exact hL x
  have hgderiv : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) u := by
    rw [← hLg]
    exact L.hasFDerivAt.comp u (hf.differentiableAt one_ne_zero).hasFDerivAt
  let e := hg.toOpenPartialHomeomorph g hgderiv one_ne_zero
  have hue : u ∈ e.source := hg.mem_toOpenPartialHomeomorph_source hgderiv one_ne_zero
  let W := e.source ∩ (c.chart.source ∩ f ⁻¹' U)
  have hW : IsOpen W := e.open_source.inter
    (c.input_smooth.continuousOn.isOpen_inter_preimage c.chart.open_source hU)
  have huW : u ∈ W := ⟨hue,hu,hbase⟩
  have hpos : 0 < (volume : Measure E) (e '' W) :=
    (e.isOpen_image_of_subset_source hW (fun _ h => h.1)).measure_pos volume
      ⟨e u,u,huW,rfl⟩
  apply pos_iff_ne_zero.mpr
  intro hzero
  have hsubset : f '' W ⊆ smoothRegularSet d n r ∩ U := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨⟨c,y,hy.2.1,rfl⟩,hy.2.2⟩
  have hnull := measure_mono_null hsubset hzero
  have hbound := Area.euclidean_image_le_of_lipschitzOn
    (s := f '' W) L.lipschitz.lipschitzOnWith (expectedDimension d n r)
  rw [hnull,mul_zero] at hbound
  have heimage : e '' W = L '' (f '' W) := by
    rw [Set.image_image]
    rfl
  have hnullE : (Measure.euclideanHausdorffMeasure (expectedDimension d n r) : Measure E)
      (e '' W) = 0 := by
    rw [heimage]
    exact le_antisymm hbound bot_le
  have hμ : (Measure.euclideanHausdorffMeasure (expectedDimension d n r) : Measure E) = volume := by
    have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E)
    simpa only [E,finrank_euclideanSpace_fin] using h
  rw [hμ] at hnullE
  exact hpos.ne' hnullE

theorem smooth_annular_volume_pos_of_nonempty (hd : 0 < d) (hr : 0 < r)
    (hne : (smoothRegularSet d n r).Nonempty) :
    0 < (Measure.euclideanHausdorffMeasure (expectedDimension d n r))
      (HomogeneousGaussian.annulus (smoothRegularSet d n r)) := by
  obtain ⟨A,hA⟩ := hne
  have hA0 : A ≠ 0 := by rintro rfl; exact Model.zero_not_mem_smoothRegular hr hA
  let t : ℝ := (3/2) / ‖A‖
  have ht : 0 < t := div_pos (by norm_num) (norm_pos_iff.mpr hA0)
  have hscaled := Model.pos_smul_mem_smoothRegular hd t ht A hA
  have hnorm : ‖t • A‖ = 3/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hA0)
  obtain ⟨c,u,hu,hcu⟩ := hscaled
  let U : Set (Tensor ℝ d n) := {B | 1 < ‖B‖ ∧ ‖B‖ < 2}
  have hU : IsOpen U := (isOpen_lt (continuous_const (y := (1 : ℝ))) (continuous_norm : Continuous fun z : Tensor ℝ d n => ‖z‖)).inter
    (isOpen_lt continuous_norm (continuous_const (y := (2 : ℝ))))
  have hbase : (c.chart u).val ∈ U := by
    change 1 < ‖(c.chart u).val‖ ∧ ‖(c.chart u).val‖ < 2
    rw [hcu,hnorm]
    norm_num
  have hpos := chart_open_inter_volume_pos c u hu U hU hbase
  exact hpos.trans_le (measure_mono (fun B hB => ⟨hB.1,hB.2.1.le,hB.2.2⟩))

theorem generic_smooth_annular_volume_pos (hd : 0 < d) (hn : ∀ j, 0 < n j)
    (hr : 2 ≤ r) (hgeneric : GenericComplexIdentifiable d n r) :
    0 < (Measure.euclideanHausdorffMeasure (expectedDimension d n r))
      (HomogeneousGaussian.annulus (smoothRegularSet d n r)) :=
  smooth_annular_volume_pos_of_nonempty hd (by omega)
    (generic_smoothRegular_nonempty hd hn hr hgeneric)

end NLA.Proofs.TR06.AlgebraicLocus

end
end

-- NLA.Proofs.TR06.ModelMeasure
section

/-! Transfer of the actual Hausdorff-volume Gaussian quantities. The only
geometric premise is the separately required full-measure smooth-chart locus;
no equality of the two regular loci at every exceptional point is assumed. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.Model
open scoped ENNReal MeasureTheory
open MeasureTheory
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

theorem inducedVolume_eq_tensorVolume (j₀ : Fin d)
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r) :
    NLA.Statements.TR06.InducedVolume n r = NLA.TR06.tensorVolume d n r := by
  have hintrinsic : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ {A | NLA.Statements.TR06.SmoothIdentifiable n r A} :=
    hfull.mono fun _ hA => smoothRegular_subset_intrinsic j₀ hA
  have heq := Measure.restrict_eq_self_of_ae_mem hintrinsic
  rw [NLA.TR06.tensorVolume,Measure.restrict_restrict_of_subset
    smoothIdentifiable_subset_sampling] at heq
  exact heq

theorem angularCondition_ae_eq_angularSlope (j₀ : Fin d)
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r) :
    NLA.Statements.TR06.AngularCondition r =ᵐ[NLA.TR06.tensorVolume d n r]
      NLA.TR06.angularSlope r :=
  hfull.mono fun A hA => angularCondition_eq_angularSlope_on_smoothRegular j₀ A hA

theorem normalizer_eq_normalization (j₀ : Fin d)
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r) :
    NLA.Statements.TR06.Normalizer n r = NLA.TR06.normalization d n r := by
  unfold NLA.Statements.TR06.Normalizer NLA.TR06.normalization NLA.TR06.unnormalizedInput
  rw [inducedVolume_eq_tensorVolume j₀ hfull,withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rfl

theorem angularIntegral_eq_weightedSlope (j₀ : Fin d)
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r) :
    NLA.Statements.TR06.AngularIntegral n r =
      ∫⁻ A, NLA.TR06.angularSlope r A * NLA.TR06.gaussianWeight A
        ∂NLA.TR06.tensorVolume d n r := by
  unfold NLA.Statements.TR06.AngularIntegral
  rw [inducedVolume_eq_tensorVolume j₀ hfull]
  apply lintegral_congr_ae
  exact (angularCondition_ae_eq_angularSlope j₀ hfull).mono fun A hA =>
    congrArg (fun z => z * NLA.TR06.gaussianWeight A) hA

/-- Exact final intrinsic finite-expectation transfer from the actual weighted
numerator and normalizer. All geometric/integrability obligations remain
explicit until supplied by their own proofs. -/
theorem finiteAngularMean_of_weightedSlope (j₀ : Fin d)
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r)
    (hpos : 0 < NLA.TR06.normalization d n r)
    (hfinite : NLA.TR06.normalization d n r < ⊤)
    (hangular : (∫⁻ A, NLA.TR06.angularSlope r A * NLA.TR06.gaussianWeight A
      ∂NLA.TR06.tensorVolume d n r) < ⊤) :
    NLA.Statements.TR06.FiniteAngularMean n r := by
  unfold NLA.Statements.TR06.FiniteAngularMean
  rw [normalizer_eq_normalization j₀ hfull,angularIntegral_eq_weightedSlope j₀ hfull]
  exact ⟨hpos,hfinite,ENNReal.div_lt_top hangular.ne hpos.ne'⟩

end NLA.Proofs.TR06.Model

end
end

-- NLA.Proofs.TR06.HomogeneousGaussianAnnuli
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Actual dyadic annuli and integrals of homogeneous functions.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal Pointwise
open MeasureTheory Set
namespace NLA.Proofs.TR06.HomogeneousGaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The actual punctured cone is covered by positive dyadic dilates of its
half-open reference annulus. No regularity or polar-coordinate premise is used. -/
theorem cone_eq_iUnion_annulus {C : Set E} (hC : PositiveCone C)
    (hzero : (0 : E) ∉ C) :
    C = ⋃ z : ℤ, (2 : ℝ) ^ z • annulus C := by
  ext x
  constructor
  · intro hx
    have hx0 : x ≠ 0 := by rintro rfl; exact hzero hx
    obtain ⟨z, hzle, hzlt⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hx0)
      (by norm_num : (1 : ℝ) < 2)
    apply mem_iUnion.mpr
    refine ⟨z, ?_⟩
    have ht : 0 < (2 : ℝ) ^ z := zpow_pos (by norm_num) z
    refine ⟨((2 : ℝ) ^ z)⁻¹ • x, ?_, by simp [ht.ne']⟩
    refine ⟨(hC _ (inv_pos.mpr ht) x).mpr hx, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      exact (le_inv_mul_iff₀ ht).mpr (by simpa using hzle)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      apply (inv_mul_lt_iff₀ ht).mpr
      simpa [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] using hzlt
  · intro hx
    obtain ⟨z, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact (hC _ (zpow_pos (by norm_num) z) y).mpr hy.1

/-- Actual Hausdorff annular integral scaling for homogeneous degree -p.
The dimension is q+p, so the resulting radial exponent is literally q. -/
theorem homogeneous_annular_integral (q p : ℕ) {C : Set E}
    (hC : MeasurableSet C) (f : E → ℝ≥0∞)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x ∈ C,
      f (t • x) = (ENNReal.ofReal (t ^ p))⁻¹ * f x)
    {t : ℝ} (ht : 0 < t) :
    (∫⁻ x in t • annulus C, f x ∂(μHE[q + p] : Measure E)) =
      ENNReal.ofReal (t ^ q) * ∫⁻ x in annulus C, f x ∂(μHE[q + p] : Measure E) := by
  rw [lintegral_scaled_set (q + p) ht]
  have heq : (∫⁻ x in annulus C, f (t • x) ∂(μHE[q+p] : Measure E)) =
      (ENNReal.ofReal (t ^ p))⁻¹ * ∫⁻ x in annulus C, f x ∂(μHE[q+p] : Measure E) := by
    rw [← lintegral_const_mul' _ _ (by finiteness : (ENNReal.ofReal (t ^ p))⁻¹ ≠ ⊤)]
    apply setLIntegral_congr_fun
    · exact hC.inter ((measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const))
    · intro x hx
      exact hhom t ht x hx.1
  rw [heq, pow_add, ENNReal.ofReal_mul (by positivity)]
  rw [mul_assoc (ENNReal.ofReal (t ^ q)),
    ← mul_assoc (ENNReal.ofReal (t ^ p)),
    ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

end NLA.Proofs.TR06.HomogeneousGaussian

end
end

-- NLA.Proofs.TR06.HomogeneousGaussianSeries
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Actual convergence of the two-sided dyadic Gaussian majorant.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Set Filter
open Topology
namespace NLA.Proofs.TR06.HomogeneousGaussian

/-- The large-radius dyadic Gaussian coefficients form a convergent real series. -/
theorem summable_dyadic_gaussian (q : ℕ) :
    Summable (fun n : ℕ => ((2 : ℝ) ^ n) ^ q * Real.exp (- ((2 : ℝ) ^ n) ^ 2 / 2)) := by
  let a : ℕ → ℝ := fun n => ((2 : ℝ) ^ n) ^ q * Real.exp (- ((2 : ℝ) ^ n) ^ 2 / 2)
  have hp (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  apply summable_of_ratio_test_tendsto_lt_one (l := 0) (by norm_num)
    (Filter.Eventually.of_forall (fun n => ne_of_gt (hp n)))
  have heq (n : ℕ) : ‖a (n + 1)‖ / ‖a n‖ =
      (2 : ℝ) ^ q * Real.exp (- (3 / 2 : ℝ) * ((2 : ℝ) ^ n) ^ 2) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hp _), abs_of_pos (hp _)]
    have hs : a (n+1) = ((2 : ℝ) ^ q *
        Real.exp (- (3 / 2 : ℝ) * ((2 : ℝ) ^ n) ^ 2)) * a n := by
      dsimp [a]
      rw [pow_succ]
      have he : - ((2 : ℝ)^n * 2)^2 / 2 =
          - (3 / 2 : ℝ) * ((2 : ℝ)^n)^2 + - ((2 : ℝ)^n)^2/2 := by ring
      rw [he, Real.exp_add, mul_pow]
      ring
    rw [hs]
    exact mul_div_cancel_right₀ _ (ne_of_gt (hp n))
  simp_rw [heq]
  have hp4 : Tendsto (fun n : ℕ => ((2 : ℝ)^n)^2) atTop atTop := by
    have he (n : ℕ) : ((2 : ℝ)^n)^2 = (4 : ℝ)^n := by
      calc
        ((2 : ℝ)^n)^2 = ((2 : ℝ)^2)^n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ = (4 : ℝ)^n := by norm_num
    simp_rw [he]
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht : Tendsto (fun n : ℕ => - (3 / 2 : ℝ) * ((2 : ℝ) ^ n) ^ 2)
      atTop atBot := hp4.const_mul_atTop_of_neg (by norm_num)
  simpa using (Real.tendsto_exp_atBot.comp ht).const_mul ((2 : ℝ) ^ q)

/-- A single real summable majorant for both halves of the dyadic cover. -/
def dyadicCoefficient (q : ℕ) : ℤ → ℝ
  | .ofNat n => ((2 : ℝ)^n)^q * Real.exp (-((2 : ℝ)^n)^2/2)
  | .negSucc n => ((1 / 2 : ℝ)^q)^(n+1)

theorem dyadicCoefficient_nonneg (q : ℕ) (z : ℤ) : 0 ≤ dyadicCoefficient q z := by
  cases z <;> simp only [dyadicCoefficient] <;> positivity

theorem summable_dyadicCoefficient {q : ℕ} (hq : 0 < q) :
    Summable (dyadicCoefficient q) := by
  apply Summable.of_nat_of_neg_add_one
  · exact summable_dyadic_gaussian q
  · change Summable (fun n : ℕ => ((1 / 2 : ℝ)^q)^(n+1))
    have hr : (1 / 2 : ℝ)^q < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    exact (summable_geometric_of_lt_one (by positivity) hr).comp_injective Nat.succ_injective

theorem tsum_dyadicCoefficient_lt_top {q : ℕ} (hq : 0 < q) :
    (∑' z : ℤ, ENNReal.ofReal (dyadicCoefficient q z)) < ⊤ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (dyadicCoefficient_nonneg q)
    (summable_dyadicCoefficient hq)]
  exact ENNReal.ofReal_lt_top


end NLA.Proofs.TR06.HomogeneousGaussian

end
end

-- NLA.Proofs.TR06.HomogeneousGaussian
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Hausdorff-cone Gaussian integrability from actual annular integrals.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal Pointwise
open MeasureTheory Set

namespace NLA.Proofs.TR06.HomogeneousGaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The actual Gaussian weight used by the tensor model. -/
def gaussian (x : E) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (- ‖x‖ ^ 2 / 2))

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gaussian_pos (x : E) : 0 < gaussian x := ENNReal.ofReal_pos.mpr (Real.exp_pos _)

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gaussian_le_one (x : E) : gaussian x ≤ 1 := by
  exact (ENNReal.ofReal_le_one).mpr (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖]))

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gaussian_le_of_norm {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : t ≤ ‖x‖) :
    gaussian x ≤ ENNReal.ofReal (Real.exp (- t ^ 2 / 2)) := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  nlinarith [norm_nonneg x]

omit [MeasurableSpace E] [BorelSpace E] in
theorem norm_lower_of_mem_scaled_annulus {C : Set E} {t : ℝ} (ht : 0 < t)
    {x : E} (hx : x ∈ t • annulus C) : t ≤ ‖x‖ := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  nlinarith [hy.2.1]

omit [NormedSpace ℝ E] in
theorem measurableSet_annulus {C : Set E} (hC : MeasurableSet C) :
    MeasurableSet (annulus C) :=
  hC.inter ((measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const))

/-- Gaussian-weighted integral on one actual dilated annulus. -/
theorem gaussian_scaled_annular_bound (q p : ℕ) {C : Set E} (hC : MeasurableSet C)
    (f : E → ℝ≥0∞)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x ∈ C,
      f (t • x) = (ENNReal.ofReal (t ^ p))⁻¹ * f x)
    {t : ℝ} (ht : 0 < t) :
    (∫⁻ x in t • annulus C, f x * gaussian x ∂(μHE[q+p] : Measure E)) ≤
      ENNReal.ofReal (t ^ q * Real.exp (- t ^ 2 / 2)) *
        ∫⁻ x in annulus C, f x ∂(μHE[q+p] : Measure E) := by
  calc
    _ ≤ ∫⁻ x in t • annulus C,
        ENNReal.ofReal (Real.exp (-t^2/2)) * f x ∂(μHE[q+p] : Measure E) := by
      apply setLIntegral_mono' ((measurableSet_annulus hC).const_smul₀ t)
      intro x hx
      rw [mul_comm _ (f x)]
      gcongr
      exact gaussian_le_of_norm ht.le (norm_lower_of_mem_scaled_annulus ht hx)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        homogeneous_annular_integral q p hC f hhom ht, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      rw [mul_comm (Real.exp (-t^2/2)) (t^q)]

/-- Full Gaussian integrability follows from the literal annular integral of a
homogeneous function. The radial exponent q is positive; no polar formula or
semialgebraic-volume theorem is assumed. -/
theorem gaussian_lintegral_lt_top (q p : ℕ) (hq : 0 < q)
    {C : Set E} (hC : MeasurableSet C) (hcone : PositiveCone C)
    (hzero : (0 : E) ∉ C) (f : E → ℝ≥0∞)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x ∈ C,
      f (t • x) = (ENNReal.ofReal (t ^ p))⁻¹ * f x)
    (hfinite : (∫⁻ x in annulus C, f x ∂(μHE[q+p] : Measure E)) < ⊤) :
    (∫⁻ x in C, f x * gaussian x ∂(μHE[q+p] : Measure E)) < ⊤ := by
  let I : ℝ≥0∞ := ∫⁻ x in annulus C, f x ∂(μHE[q+p] : Measure E)
  have hb (z : ℤ) :
      (∫⁻ x in (2 : ℝ)^z • annulus C, f x * gaussian x ∂(μHE[q+p] : Measure E)) ≤
      ENNReal.ofReal (dyadicCoefficient q z) * I := by
    cases z with
    | ofNat n =>
      simpa [dyadicCoefficient, Int.ofNat_eq_natCast, I] using
        gaussian_scaled_annular_bound q p hC f hhom (pow_pos (by norm_num) n)
    | negSucc n =>
      have ht : 0 < (2 : ℝ) ^ (Int.negSucc n) := zpow_pos (by norm_num) _
      calc
        _ ≤ ∫⁻ x in (2 : ℝ)^(Int.negSucc n) • annulus C,
            f x ∂(μHE[q+p] : Measure E) := by
          apply lintegral_mono
          intro x
          calc
            f x * gaussian x ≤ f x * 1 := by gcongr; exact gaussian_le_one x
            _ = f x := mul_one _
        _ = ENNReal.ofReal (((2 : ℝ)^(Int.negSucc n))^q) * I :=
          homogeneous_annular_integral q p hC f hhom ht
        _ = _ := by
          congr 2
          simp only [dyadicCoefficient, zpow_negSucc, inv_pow, one_div]
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  calc
    _ ≤ ∑' z : ℤ, ∫⁻ x in (2 : ℝ)^z • annulus C,
        f x * gaussian x ∂(μHE[q+p] : Measure E) := by
      conv_lhs => rw [cone_eq_iUnion_annulus hcone hzero]
      exact lintegral_iUnion_le _ _
    _ ≤ ∑' z : ℤ, ENNReal.ofReal (dyadicCoefficient q z) * I := ENNReal.tsum_le_tsum hb
    _ = (∑' z : ℤ, ENNReal.ofReal (dyadicCoefficient q z)) * I := ENNReal.tsum_mul_right
    _ < ⊤ := ENNReal.mul_lt_top (tsum_dyadicCoefficient_lt_top hq) hfinite

end NLA.Proofs.TR06.HomogeneousGaussian

end
end

-- NLA.Proofs.TR06.HomogeneousGaussianMean
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
The p=0 and p=1 consequences for the actual Gaussian measure and numerator.
These are support gates; tensor annular bounds and locus correspondences remain
separate actual-model obligations.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal Pointwise
open MeasureTheory Set
namespace NLA.Proofs.TR06.HomogeneousGaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
theorem measurable_gaussian : Measurable (gaussian : E → ℝ≥0∞) := by
  unfold gaussian
  fun_prop

/-- Positive actual annular volume forces a positive Gaussian normalizer. -/
theorem gaussian_normalizer_pos (k : ℕ) {C : Set E}
    (hpos : 0 < (μHE[k] : Measure E) (annulus C)) :
    0 < ∫⁻ x in C, gaussian x ∂(μHE[k] : Measure E) := by
  rw [setLIntegral_pos_iff measurable_gaussian]
  have hs : Function.support (gaussian : E → ℝ≥0∞) = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (gaussian_pos x).ne'
  rw [hs, Set.univ_inter]
  exact hpos.trans_le (measure_mono (fun _ hx => hx.1))

/-- Finite annular Hausdorff volume gives a finite actual Gaussian normalizer. -/
theorem gaussian_normalizer_lt_top {k : ℕ} (hk : 0 < k)
    {C : Set E} (hC : MeasurableSet C) (hcone : PositiveCone C)
    (hzero : (0 : E) ∉ C) (hfinite : (μHE[k] : Measure E) (annulus C) < ⊤) :
    (∫⁻ x in C, gaussian x ∂(μHE[k] : Measure E)) < ⊤ := by
  have h := gaussian_lintegral_lt_top k 0 hk hC hcone hzero (fun _ => 1)
    (by intro t ht x hx; simp) (by simpa using hfinite)
  simpa using h

/-- A degree -1 angular function has finite Gaussian numerator whenever its
literal annular integral is finite and the cone dimension exceeds one. -/
theorem gaussian_numerator_lt_top {k : ℕ} (hk : 1 < k)
    {C : Set E} (hC : MeasurableSet C) (hcone : PositiveCone C)
    (hzero : (0 : E) ∉ C) (f : E → ℝ≥0∞)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x ∈ C,
      f (t • x) = (ENNReal.ofReal t)⁻¹ * f x)
    (hfinite : (∫⁻ x in annulus C, f x ∂(μHE[k] : Measure E)) < ⊤) :
    (∫⁻ x in C, f x * gaussian x ∂(μHE[k] : Measure E)) < ⊤ := by
  have hk' : k - 1 + 1 = k := by omega
  have h := gaussian_lintegral_lt_top (k-1) 1 (by omega) hC hcone hzero f
    (by simpa using hhom) (by simpa only [hk'] using hfinite)
  simpa only [hk'] using h

/-- The actual normalized expectation is finite once the annular geometric
inputs are supplied. Every quantity here is its literal Hausdorff integral. -/
theorem finite_gaussian_mean_of_annulus {k : ℕ} (hk : 1 < k)
    {C : Set E} (hC : MeasurableSet C) (hcone : PositiveCone C)
    (hzero : (0 : E) ∉ C) (f : E → ℝ≥0∞)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x ∈ C,
      f (t • x) = (ENNReal.ofReal t)⁻¹ * f x)
    (hvolpos : 0 < (μHE[k] : Measure E) (annulus C))
    (hvolfinite : (μHE[k] : Measure E) (annulus C) < ⊤)
    (hfinite : (∫⁻ x in annulus C, f x ∂(μHE[k] : Measure E)) < ⊤) :
    let Z := ∫⁻ x in C, gaussian x ∂(μHE[k] : Measure E)
    0 < Z ∧ Z < ⊤ ∧
      (∫⁻ x in C, f x * gaussian x ∂(μHE[k] : Measure E)) / Z < ⊤ := by
  dsimp only
  have hZpos := gaussian_normalizer_pos k hvolpos
  have hZfin := gaussian_normalizer_lt_top (by omega : 0 < k) hC hcone hzero hvolfinite
  refine ⟨hZpos, hZfin, ?_⟩
  exact ENNReal.div_lt_top
    (gaussian_numerator_lt_top hk hC hcone hzero f hhom hfinite).ne hZpos.ne'

end NLA.Proofs.TR06.HomogeneousGaussian

end
end

-- NLA.Proofs.TR06.ModelGaussian
section

/-! Instantiation of the proved Hausdorff-cone integration theorem with the
actual tensor smooth locus and actual angular slope. Only the literal annular
geometric bounds and the separately required full-measure theorem remain. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.Model
open scoped BigOperators ENNReal MeasureTheory
open MeasureTheory
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

theorem expectedDimension_gt_one (hr : 1 < r) : 1 < NLA.TR06.expectedDimension d n r := by
  have h : r ≤ r * (1 + ∑ j : Fin d, (n j - 1)) := Nat.le_mul_of_pos_right r (by omega)
  exact hr.trans_le h

theorem smoothVolume_eq_tensorVolume
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r) :
    (Measure.euclideanHausdorffMeasure (NLA.TR06.expectedDimension d n r)).restrict
      (NLA.TR06.smoothRegularSet d n r) = NLA.TR06.tensorVolume d n r := by
  have heq := Measure.restrict_eq_self_of_ae_mem hfull
  rw [NLA.TR06.tensorVolume,Measure.restrict_restrict_of_subset
    NLA.TR06.smoothRegularSet_subset_identifiable] at heq
  exact heq

theorem smooth_gaussianNormalizer_eq_normalization
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r) :
    (∫⁻ A in NLA.TR06.smoothRegularSet d n r,
      HomogeneousGaussian.gaussian A
        ∂Measure.euclideanHausdorffMeasure (NLA.TR06.expectedDimension d n r)) =
      NLA.TR06.normalization d n r := by
  rw [smoothVolume_eq_tensorVolume hfull]
  unfold NLA.TR06.normalization NLA.TR06.unnormalizedInput
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rfl

theorem smooth_weightedSlope_eq_weightedSlope
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r) :
    (∫⁻ A in NLA.TR06.smoothRegularSet d n r,
      NLA.TR06.angularSlope r A * HomogeneousGaussian.gaussian A
        ∂Measure.euclideanHausdorffMeasure (NLA.TR06.expectedDimension d n r)) =
      ∫⁻ A, NLA.TR06.angularSlope r A * NLA.TR06.gaussianWeight A
        ∂NLA.TR06.tensorVolume d n r := by
  rw [smoothVolume_eq_tensorVolume hfull]
  rfl

/-- This is a reduction with explicit actual geometric obligations, rather
than a proof of the full target or an assumed analytic model oracle. -/
theorem finiteAngularMean_of_actualAnnularBounds
    (hd : 0 < d) (hr : 1 < r)
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r)
    (hvolpos : 0 < (Measure.euclideanHausdorffMeasure (NLA.TR06.expectedDimension d n r))
      (HomogeneousGaussian.annulus (NLA.TR06.smoothRegularSet d n r)))
    (hvolfinite : (Measure.euclideanHausdorffMeasure (NLA.TR06.expectedDimension d n r))
      (HomogeneousGaussian.annulus (NLA.TR06.smoothRegularSet d n r)) < ⊤)
    (hangular : (∫⁻ A in HomogeneousGaussian.annulus (NLA.TR06.smoothRegularSet d n r),
      NLA.TR06.angularSlope r A
        ∂Measure.euclideanHausdorffMeasure (NLA.TR06.expectedDimension d n r)) < ⊤) :
    NLA.Statements.TR06.FiniteAngularMean n r := by
  have hcone : HomogeneousGaussian.PositiveCone (NLA.TR06.smoothRegularSet d n r) :=
    fun t ht A => pos_smul_mem_smoothRegular_iff hd t ht A
  have hhom : ∀ t : ℝ, 0 < t → ∀ A ∈ NLA.TR06.smoothRegularSet d n r,
      NLA.TR06.angularSlope r (t • A) =
        (ENNReal.ofReal t)⁻¹ * NLA.TR06.angularSlope r A := by
    intro t ht A _
    rw [angularSlope_pos_smul hd t ht A,div_eq_mul_inv,mul_comm]
  have hpos := HomogeneousGaussian.gaussian_normalizer_pos
    (NLA.TR06.expectedDimension d n r) hvolpos
  have hfinite := HomogeneousGaussian.gaussian_normalizer_lt_top
    (by have := expectedDimension_gt_one (d := d) (n := n) hr; omega)
    measurableSet_smoothRegular hcone (zero_not_mem_smoothRegular (by omega)) hvolfinite
  have hnum := HomogeneousGaussian.gaussian_numerator_lt_top (expectedDimension_gt_one hr)
    measurableSet_smoothRegular hcone (zero_not_mem_smoothRegular (by omega))
    (NLA.TR06.angularSlope r) hhom hangular
  rw [smooth_gaussianNormalizer_eq_normalization hfull] at hpos hfinite
  rw [smooth_weightedSlope_eq_weightedSlope hfull] at hnum
  exact finiteAngularMean_of_weightedSlope ⟨0,hd⟩ hfull hpos hfinite hnum

end NLA.Proofs.TR06.Model

end
end

-- NLA.Proofs.TR06.ModelMeasureRestoration
section

/-! Exact restoration of the retained C1/source volumes, Gaussian input laws,
and expectations from the actual full-measure smooth chart locus. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.Model
open scoped ENNReal MeasureTheory
open MeasureTheory
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

theorem regularVolume_eq_tensorVolume
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r) :
    NLA.TR06.regularVolume d n r = NLA.TR06.tensorVolume d n r := by
  have hreg := hfull.mono fun _ hA => NLA.TR06.smoothRegularSet_subset_regularSet hA
  have heq := Measure.restrict_eq_self_of_ae_mem hreg
  rw [NLA.TR06.tensorVolume,Measure.restrict_restrict_of_subset
    NLA.TR06.regularSet_subset_identifiable] at heq
  exact heq

theorem sourceVolume_eq_tensorVolume
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r) :
    NLA.TR06.sourceVolume d n r = NLA.TR06.tensorVolume d n r := by
  have hsource := hfull.mono fun _ hA => NLA.TR06.smoothRegularSet_subset_sourceSmoothSet hA
  have heq := Measure.restrict_eq_self_of_ae_mem hsource
  rw [NLA.TR06.tensorVolume,Measure.restrict_restrict_of_subset
    NLA.TR06.sourceSmoothSet_subset_identifiable] at heq
  exact heq

theorem regularNormalization_eq_normalization
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r) :
    NLA.TR06.regularNormalization d n r = NLA.TR06.normalization d n r := by
  unfold NLA.TR06.regularNormalization NLA.TR06.normalization NLA.TR06.unnormalizedInput
  rw [regularVolume_eq_tensorVolume hfull,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]

theorem sourceNormalization_eq_normalization
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r) :
    NLA.TR06.sourceNormalization d n r = NLA.TR06.normalization d n r := by
  unfold NLA.TR06.sourceNormalization NLA.TR06.normalization NLA.TR06.unnormalizedInput
  rw [sourceVolume_eq_tensorVolume hfull,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]

theorem regularInputMeasure_eq_inputMeasure
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r) :
    NLA.TR06.regularInputMeasure d n r = NLA.TR06.inputMeasure d n r := by
  unfold NLA.TR06.regularInputMeasure NLA.TR06.inputMeasure NLA.TR06.unnormalizedInput
  rw [regularNormalization_eq_normalization hfull,regularVolume_eq_tensorVolume hfull]

theorem sourceInputMeasure_eq_inputMeasure
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r) :
    NLA.TR06.sourceInputMeasure d n r = NLA.TR06.inputMeasure d n r := by
  unfold NLA.TR06.sourceInputMeasure NLA.TR06.inputMeasure NLA.TR06.unnormalizedInput
  rw [sourceNormalization_eq_normalization hfull,sourceVolume_eq_tensorVolume hfull]

theorem inputMeasure_isProbability
    (hpos : 0 < NLA.TR06.normalization d n r)
    (hfinite : NLA.TR06.normalization d n r < ⊤) :
    IsProbabilityMeasure (NLA.TR06.inputMeasure d n r) := by
  constructor
  change (NLA.TR06.normalization d n r)⁻¹ * NLA.TR06.normalization d n r = 1
  exact ENNReal.inv_mul_cancel hpos.ne' hfinite.ne

theorem aemeasurable_angularSlope_tensorVolume
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r) :
    AEMeasurable (NLA.TR06.angularSlope (d := d) (n := n) r) (NLA.TR06.tensorVolume d n r) := by
  rw [← smoothVolume_eq_tensorVolume hfull]
  exact aemeasurable_angularSlope_smoothVolume

theorem inputMeasure_absolutelyContinuous :
    NLA.TR06.inputMeasure d n r ≪ NLA.TR06.tensorVolume d n r :=
  Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

theorem normalized_angularIntegral_eq
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r) :
    (∫⁻ A, NLA.TR06.angularSlope r A ∂NLA.TR06.inputMeasure d n r) =
      (∫⁻ A, NLA.TR06.angularSlope r A * NLA.TR06.gaussianWeight A
        ∂NLA.TR06.tensorVolume d n r) / NLA.TR06.normalization d n r := by
  have hg : Measurable (NLA.TR06.gaussianWeight (d := d) (n := n)) :=
    HomogeneousGaussian.measurable_gaussian
  unfold NLA.TR06.inputMeasure NLA.TR06.unnormalizedInput
  rw [lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul₀ hg.aemeasurable
    (aemeasurable_angularSlope_tensorVolume hfull)]
  simp only [smul_eq_mul,Pi.mul_apply,div_eq_mul_inv]
  rw [mul_comm]
  congr 1
  exact lintegral_congr fun A => mul_comm _ _

theorem sourceAngular_ae_eq_angularSlope
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r) :
    NLA.TR06.sourceAngular d n r =ᵐ[NLA.TR06.tensorVolume d n r] NLA.TR06.angularSlope r :=
  hfull.mono fun _ hA => NLA.TR06.sourceAngular_eq_angularSlope_on_smoothRegularSet hA

theorem aemeasurable_sourceAngular_inputMeasure
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r) :
    AEMeasurable (NLA.TR06.sourceAngular d n r) (NLA.TR06.inputMeasure d n r) := by
  have heq : NLA.TR06.sourceAngular d n r =ᵐ[NLA.TR06.inputMeasure d n r]
      NLA.TR06.angularSlope r :=
    inputMeasure_absolutelyContinuous.ae_le (sourceAngular_ae_eq_angularSlope hfull)
  exact ((aemeasurable_angularSlope_tensorVolume hfull).mono_ac
    inputMeasure_absolutelyContinuous).congr heq.symm

theorem normalized_sourceAngularIntegral_eq
    (hfull : ∀ᵐ A ∂NLA.TR06.tensorVolume d n r,
      A ∈ NLA.TR06.smoothRegularSet d n r) :
    (∫⁻ A, NLA.TR06.sourceAngular d n r A ∂NLA.TR06.sourceInputMeasure d n r) =
      (∫⁻ A, NLA.TR06.angularSlope r A * NLA.TR06.gaussianWeight A
        ∂NLA.TR06.tensorVolume d n r) / NLA.TR06.normalization d n r := by
  rw [sourceInputMeasure_eq_inputMeasure hfull,← normalized_angularIntegral_eq hfull]
  exact lintegral_congr_ae (inputMeasure_absolutelyContinuous.ae_le
    (sourceAngular_ae_eq_angularSlope hfull))

end NLA.Proofs.TR06.Model

end
end

-- NLA.Proofs.TR06.Final
section

set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06
open NLA.TR06

/-- The complete unchanged intrinsic target, including the literal
volume-Gaussian law and intrinsic angular derivative condition. -/
theorem target : NLA.Statements.TR06.Target := by
  intro d n r hd hn hr hgeneric
  have hd0 : 0 < d := by omega
  have hn0 : ∀ j, 0 < n j := fun j => by have := hn j; omega
  have hr2 : 2 ≤ r := by omega
  have hgen := (Model.generic_iff (d := d) (n := n) (r := r)).mp hgeneric
  have hfull := AlgebraicLocus.generic_smoothRegular_full_measure hd0 hn0 hr2 hgen
  have hpos := AlgebraicLocus.generic_smooth_annular_volume_pos hd0 hn0 hr2 hgen
  have hfinite := normalizedAnnularGraph_volume_lt_top (n := n) (r := r) hd0
  obtain ⟨hvol,hangular⟩ := NormalizedGraphArea.actualAnnularBounds_of_graphVolume_lt_top hd0 hfinite
  exact Model.finiteAngularMean_of_actualAnnularBounds hd0 (by omega) hfull hpos hvol hangular

end NLA.Proofs.TR06

end
end

