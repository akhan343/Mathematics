module

public import RA17.C3.Defs
public import RA17.Seven.Orbit
public import RA17.Bands.Count
import Mathlib.Tactic

/-! Count generically independent coefficients after complex rescaling. -/
@[expose] public section
noncomputable section
namespace RA17.C3
variable {D : ℕ}
open Finset IntermediateField

private def pivot (A : Bands.CMat D) (z : Z D) : Fin (D+1) :=
  if h : z ∈ support A then (mem_support.mp h).choose else 0

private lemma pivot_spec {A : Bands.CMat D} {z : Z D} (h : z ∈ support A) :
    ∃ j, A (pivot A z) j ≠ 0 ∧ idx (pivot A z) j = z := by
  rw [pivot,dite_eq_left h]; exact (mem_support.mp h).choose_spec

private def omitAt (A : Bands.CMat D) (z : Z D) : Finset (Key D) :=
  (univ.filter fun i : Fin (D+1) => i.val < quota z).image (fun i => (z,i,pivot A z))

private lemma omitted (A : Bands.CMat D) (z : Z D) : (omitAt A z).card = quota z := by
  rw [omitAt,card_image_of_injective _ (by intro i j h; simpa using h)]
  let f : Fin (quota z) → Fin (D+1) := Fin.castLE (by unfold quota; omega)
  have he : univ.filter (fun i : Fin (D+1) => i.val < quota z) = univ.image f := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_image]
    exact ⟨fun h => ⟨⟨i.val,h⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.isLt⟩
  rw [he,card_image_of_injective _ (by intro i j h; have he := congrArg Fin.val h; exact Fin.ext he),
    card_univ,Fintype.card_fin]

private def omittedTests (A : Bands.CMat D) := (support A).biUnion (omitAt A)

private lemma coef_count (A : Bands.CMat D) : (omittedTests A).card = need (support A) := by
  have hdis : (↑(support A) : Set (Z D)).PairwiseDisjoint (omitAt A) := by
    intro i _ j _ ne
    refine disjoint_left.mpr ?_
    intro s hsi hsj
    obtain ⟨l,_,rfl⟩ := mem_image.mp hsi
    obtain ⟨v,_,he⟩ := mem_image.mp hsj
    exact ne (congrArg (fun t : Key D => t.1) he.symm)
  rw [omittedTests,card_biUnion hdis]
  simp only [omitted,need]

private lemma known {A : Bands.CMat D} {z : Z D} (l : Fin (D+1))
    (i : Fin (D+1)) (hi : i ≠ pivot A z) : (z,l,i) ∉ omittedTests A := by
  intro hm
  obtain ⟨y,_,hm⟩ := mem_biUnion.mp hm
  obtain ⟨j,_,he⟩ := mem_image.mp hm
  have he' : y = z := congrArg (fun t : Key D => t.1) he
  subst y
  exact hi (congrArg (fun t : Key D => t.2.2) he.symm)

private lemma solve {q : Key D → ℂ} {A : Bands.CMat D} (hv : Valid q A)
    {K : Type} [Field K] [Algebra K ℂ] (F : IntermediateField K ℂ) (hF : ∀ i j, A i j ∈ F)
    (hfree : ∀ s, s ∉ omittedTests A → q s ∈ F) (s : Key D) : q s ∈ F := by
  by_cases h : s ∉ omittedTests A
  · exact hfree _ h
  obtain ⟨z,hz,hs⟩ := mem_biUnion.mp (not_not.mp h)
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hs
  obtain ⟨j,hj,he⟩ := pivot_spec hz
  let f := fun i => ∑ k, if idx i k = z then q (z,l,i) * A i k else 0
  have hsum : (∑ i, f i) = 0 := hv z l (mem_filter.mp hl).2
  have hpart : ∑ i ∈ univ.erase (pivot A z), f i ∈ F := by
    refine F.sum_mem fun i hi => F.sum_mem fun k _ => ?_
    split
    · exact F.mul_mem (hfree _ (known l i (mem_erase.mp hi).1)) (hF i k)
    · exact F.zero_mem
  have heq : f (pivot A z) = q (z,l,pivot A z)*A (pivot A z) j := by
    unfold f
    rw [sum_eq_single j]
    · rw [ite_eq_left he]
    · intro k _ hk
      rw [ite_eq_right (by intro hh; have hee := congrArg Fin.val (hh.trans he.symm); simp only [idx] at hee; omega)]
    · simp
  rw [← add_sum_erase _ f (mem_univ (pivot A z)),heq] at hsum
  have hm := F.div_mem (F.neg_mem hpart) (hF (pivot A z) j)
  rwa [← eq_neg_of_add_eq_zero_left hsum, mul_div_cancel_right₀ _ hj] at hm

private abbrev M := AlgebraicIndependent.matroid ℚ ℂ
private theorem size_le {ι : Type} [Fintype ι] {x : ι → ℂ}
    (hx : AlgebraicIndependent ℚ x) {S : Finset ℂ}
    (hs : ∀ i, x i ∈ M.closure (S : Set ℂ)) : Fintype.card ι ≤ S.card := by
  classical

  have hi : M.Indep (Set.range x) :=
    AlgebraicIndependent.matroid_indep_iff.mpr hx.to_subtype_range
  have h := M.eRk_mono (Set.range_subset_iff.mpr hs)
  rw [hi.eRk_eq_encard, M.eRk_closure_eq] at h
  have he := h.trans (M.eRk_le_encard (S : Set ℂ))
  have heq : Set.range x = ((univ.image x : Finset ℂ) : Set ℂ) := by simp
  rw [heq,Set.encard_coe_eq_coe_finsetCard,Set.encard_coe_eq_coe_finsetCard,
    card_image_of_injective _ hx.injective,card_univ] at he
  exact_mod_cast he

private theorem compressed {q : Key D → ℂ} {A : Bands.CMat D} (hv : Valid q A)
    (S : Finset ℂ) (hS : ∀ i j, IsAlgebraic (adjoin ℚ (S : Set ℂ)) (A i j)) :
    ∃ U : Finset ℂ, U.card + need (support A) ≤ S.card + Fintype.card (Key D) ∧
      (∀ i, q i ∈ M.closure (U : Set ℂ)) ∧ ∀ i j, A i j ∈ M.closure (U : Set ℂ) := by
  classical
  let L := univ \ omittedTests A
  let U := S ∪ L.image q
  have hc : U.card ≤ S.card + L.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have hl : L.card + need (support A) = Fintype.card (Key D) := by
    rw [← coef_count A,show L = _ from rfl,card_sdiff_of_subset (subset_univ _),card_univ,
      Nat.sub_add_cancel (card_le_univ _)]
  have ha (i j) : A i j ∈ M.closure (U : Set ℂ) :=
    M.closure_mono (coe_subset.mpr subset_union_left) (Seven.closure_adjoin S _ (hS i j))
  refine ⟨U,by omega,?_,ha⟩
  let F := algebraicClosure (adjoin ℚ (U : Set ℂ)) ℂ
  have hm (x : ℂ) (h : x ∈ M.closure (U : Set ℂ)) : x ∈ F := by
    rw [M, AlgebraicIndependent.matroid_closure_eq] at h
    exact mem_algebraicClosure_iff.mpr (IntermediateField.isAlgebraic_adjoin_iff.mpr h)
  have hfree (s) (h : s ∉ omittedTests A) : q s ∈ F := by
    apply hm
    exact M.subset_closure _ (by simp [M]) (show q s ∈ U from
      mem_union_right _ (mem_image_of_mem q (show s ∈ L from mem_sdiff.mpr ⟨mem_univ _,h⟩)))
  exact fun i => Seven.closure_adjoin U _ (mem_algebraicClosure_iff.mp
    (solve hv F (fun i j => hm _ (ha i j)) hfree i))

theorem contradiction_count {q : Key D → ℂ} {a b : ℂ} {A : Bands.CMat D}
    (hq : AlgebraicIndependent ℚ (Sum.elim q (fun t : Bool => if t then a else b)))
    (hv : Valid q A) (ha : ∃ i j, A i j = a) (hb : ¬support A ⊆ {middle D} → ∃ i j, A i j = b)
    (S : Finset ℂ) (hs : S.card ≤ need (support A) + if support A ⊆ {middle D} then 0 else 1)
    (hS : ∀ i j, IsAlgebraic (adjoin ℚ (S : Set ℂ)) (A i j)) : False := by
  classical
  obtain ⟨U,hu,hqU,hA⟩ := compressed hv S hS
  obtain ⟨i,j,rfl⟩ := ha
  by_cases h : support A ⊆ {middle D}
  · rw [ite_eq_left h] at hs
    have hsub : M.closure (U : Set ℂ) ⊆ M.closure (↑(insert b U) : Set ℂ) :=
      M.closure_mono (coe_subset.mpr (subset_insert _ _))
    have hn := size_le (S := insert b U) hq (by
      rintro (l|(_|_))
      · exact hsub (hqU l)
      · exact M.subset_closure _ (by simp [M]) (show b ∈ insert b U from mem_insert_self _ _)
      · exact hsub (hA i j))
    rw [Fintype.card_sum,Fintype.card_bool] at hn
    have := card_insert_le b U
    omega
  · rw [ite_eq_right h] at hs
    obtain ⟨k,l,rfl⟩ := hb h
    have hn := size_le (S := U) hq (by
      rintro (m|(_|_))
      · exact hqU m
      · exact hA k l
      · exact hA i j)
    rw [Fintype.card_sum,Fintype.card_bool] at hn
    omega

#print axioms contradiction_count
end RA17.C3
