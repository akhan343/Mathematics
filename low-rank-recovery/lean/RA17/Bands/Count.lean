module

public import RA17.Bands.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Tactic

/-! Generic systems. One coefficient per active test is recovered by dividing
by a nonzero entry. All signed bands are treated over the complex numbers. -/

@[expose] public section
namespace RA17.Bands
open Finset IntermediateField
noncomputable section

theorem generators {ι : Type} [Fintype ι] {x : ι → ℂ}
    (hx : AlgebraicIndependent ℚ x) {S : Finset ℂ}
    (hs : ∀ i, x i ∈ adjoin ℚ (S : Set ℂ)) : Fintype.card ι ≤ S.card := by
  classical
  let M := AlgebraicIndependent.matroid ℚ ℂ
  have hi : M.Indep (Set.range x) :=
    AlgebraicIndependent.matroid_indep_iff.mpr hx.to_subtype_range
  have hsub : Set.range x ⊆ M.closure (S : Set ℂ) := by
    rw [show M = AlgebraicIndependent.matroid ℚ ℂ from rfl,
      AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    let R := Algebra.adjoin ℚ (S : Set ℂ)
    have aux : ∀ z ∈ adjoin ℚ (S : Set ℂ), IsAlgebraic R z := by
      intro z hz
      induction hz using IntermediateField.adjoin_induction with
      | mem y hy => exact isAlgebraic_algebraMap (A := ℂ) (⟨y,Algebra.subset_adjoin hy⟩ : R)
      | algebraMap y => exact isAlgebraic_algebraMap (A := ℂ) (⟨_,R.algebraMap_mem y⟩ : R)
      | add _ _ _ _ ha hb => exact ha.add hb
      | inv _ _ ha => exact ha.inv
      | mul _ _ _ _ ha hb => exact ha.mul hb
    exact aux _ (hs i)
  have h := M.eRk_mono hsub
  rw [hi.eRk_eq_encard, M.eRk_closure_eq] at h
  have he := h.trans (M.eRk_le_encard (S : Set ℂ))
  have heq : Set.range x = ((univ.image x : Finset ℂ) : Set ℂ) := by simp
  rw [heq,Set.encard_coe_eq_coe_finsetCard,Set.encard_coe_eq_coe_finsetCard,
    card_image_of_injective _ hx.injective,card_univ] at he
  exact_mod_cast he

variable {d p : ℕ}

private def sz (d z : ℕ) : Fin (2*d+1) := ⟨min z (2*d),by omega⟩

private lemma small {A : CMat d} {z : ℕ} (h : z ∈ supp A) : (sz d z).val = z := by
  obtain ⟨i,j,_,rfl⟩ := mem_supp.mp h
  simp only [sz]; omega

private def pivot (A : CMat d) (z : ℕ) : Fin (d+1) :=
  if h : z ∈ supp A then (mem_supp.mp h).choose else 0

private lemma pivot_spec {A : CMat d} {z : ℕ} (h : z ∈ supp A) :
    ∃ j, A (pivot A z) j ≠ 0 ∧ (pivot A z).val+j.val=z := by
  rw [pivot,dite_eq_left h]; exact (mem_supp.mp h).choose_spec

private def omitAt (A : CMat d) (p z : ℕ) : Finset (Slot d) :=
  (univ.filter fun i : Fin 3 => i.val < budget d p z).image
    (fun i => (sz d z,i,pivot A z))

private lemma omitted (A : CMat d) (p z : ℕ) :
    (omitAt A p z).card = budget d p z := by
  rw [omitAt,card_image_of_injective _ (by intro i j h; simpa using h)]
  unfold budget
  split_ifs <;> decide

private def omittedTests (p : ℕ) (A : CMat d) := (supp A).biUnion (omitAt A p)

private lemma coef_count {A : CMat d} (hp : 0 < p) (hd : p < d)
    (h1 : d+p ∈ supp A) (h2 : d-p ∈ supp A)
    (h3 : 0 ∉ supp A) (h4 : 2*d ∉ supp A) :
    (omittedTests p A).card + 2 = 2 * (supp A).card + if d ∈ supp A then 1 else 0 := by
  have hdis : (↑(supp A) : Set ℕ).PairwiseDisjoint (omitAt A p) := by
    intro i hi j hj ne
    refine disjoint_left.mpr ?_
    intro s hsi hsj
    have hsi' : s.1.val = i := by
      obtain ⟨l,_,rfl⟩ := mem_image.mp hsi
      exact small hi
    obtain ⟨l,_,rfl⟩ := mem_image.mp hsj
    exact ne (hsi'.symm.trans (small hj))
  have hf (i) (hi : i ∈ supp A) :
      budget d p i + ((if i=d+p then 1 else 0) + (if i=d-p then 1 else 0)) =
      2 + if i=d then 1 else 0 := by
    have ho : i ≠ 0 := fun h => h3 (h ▸ hi)
    have hl : i ≠ 2*d := fun h => h4 (h ▸ hi)
    unfold budget
    split_ifs <;> omega
  have hsum := sum_congr (s₁ := supp A) rfl hf
  rw [omittedTests,card_biUnion hdis]
  simp_rw [omitted]
  simp [sum_add_distrib,h1,h2,mul_comm] at hsum ⊢
  exact hsum

private lemma known {A : CMat d} {z : ℕ} (h : z ∈ supp A) (l : Fin 3)
    (i : Fin (d+1)) (hi : i ≠ pivot A z) : (sz d z,l,i) ∉ omittedTests p A := by
  intro hm
  obtain ⟨y,hy,hm⟩ := mem_biUnion.mp hm
  obtain ⟨j,_,he⟩ := mem_image.mp hm
  have he' : (sz d y).val = (sz d z).val := congrArg (fun t : Slot d => t.1.val) he
  rw [small h,small hy] at he'
  subst y
  exact hi (congrArg (fun t : Slot d => t.2.2) he.symm)

private lemma solve {q : Slot d → ℂ} {A : CMat d} (hv : Valid p q A)
    (F : IntermediateField ℚ ℂ) (hF : ∀ i j, A i j ∈ F)
    (hfree : ∀ s, s ∉ omittedTests p A → q s ∈ F) (s : Slot d) : q s ∈ F := by
  by_cases h : s ∉ omittedTests p A
  · exact hfree _ h
  obtain ⟨z,hz,hs⟩ := mem_biUnion.mp (not_not.mp h)
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hs
  obtain ⟨j,hj,he⟩ := pivot_spec hz
  let f := fun (i : Fin (d+1)) => ∑ k : Fin (d+1),
    if i.val+k.val=(sz d z).val then q (sz d z,l,i) * A i k else 0
  have hsum : (∑ i, f i) = 0 :=
    hv (sz d z) l (by rw [small hz]; exact (mem_filter.mp hl).2)
  have hpart : ∑ i ∈ univ.erase (pivot A z), f i ∈ F := by
    refine F.sum_mem fun i hi => F.sum_mem fun k _ => ?_
    split
    · exact F.mul_mem (hfree _ (known hz l i (mem_erase.mp hi).1)) (hF i k)
    · exact F.zero_mem
  have heq : f (pivot A z) = q (sz d z,l,pivot A z)*A (pivot A z) j := by
    unfold f
    rw [sum_eq_single j]
    · rw [ite_eq_left (by rw [small hz]; exact he)]
    · intro k _ hk
      rw [ite_eq_right (by rw [small hz]; omega)]
    · simp
  rw [← add_sum_erase _ f (mem_univ (pivot A z)),heq] at hsum
  have hm := F.div_mem (F.neg_mem hpart) (hF (pivot A z) j)
  rwa [← eq_neg_of_add_eq_zero_left hsum, mul_div_cancel_right₀ _ hj] at hm

theorem lower_count {q : Slot d → ℂ} {a b : ℂ} {A : CMat d}
    (hp : 0 < p) (hd : p < d)
    (hq : AlgebraicIndependent ℚ (Sum.elim q (fun t : Bool => if t then a else b)))
    (hv : Valid p q A) (h1 : d+p ∈ supp A) (h2 : d-p ∈ supp A)
    (h3 : 0 ∉ supp A) (h4 : 2*d ∉ supp A)
    (ha : ∃ i j, A i j = a) (hb : ∃ i j, A i j = b)
    (S : Finset ℂ) (hS : ∀ i j, A i j ∈ adjoin ℚ (S : Set ℂ)) :
    2*(supp A).card + (if d ∈ supp A then 1 else 0) ≤ S.card := by
  classical
  let L := (univ \ omittedTests p A)
  let U := S ∪ L.image q
  let F := adjoin ℚ (U : Set ℂ)
  have hF (i j) : A i j ∈ F :=
    (IntermediateField.adjoin.mono ℚ _ _ (coe_subset.mpr subset_union_left)) (hS i j)
  have hfree (s) (h : s ∉ omittedTests p A) : q s ∈ F :=
    IntermediateField.subset_adjoin ℚ _ (show q s ∈ U from
      mem_union_right _ (mem_image_of_mem q (show s ∈ L from mem_sdiff.mpr ⟨mem_univ _,h⟩)))
  have hg := generators (S := U) hq (by
    rintro (i|(_|_))
    · exact solve hv F hF hfree i
    · obtain ⟨i,j,rfl⟩ := hb
      exact hF i j
    · obtain ⟨i,j,rfl⟩ := ha
      exact hF i j)
  rw [Fintype.card_sum,Fintype.card_bool] at hg
  have hc : U.card ≤ S.card + L.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have hl : L.card + (omittedTests p A).card = Fintype.card (Slot d) := by
    rw [show L = _ from rfl,card_sdiff_of_subset (subset_univ _),card_univ,
      Nat.sub_add_cancel (card_le_univ _)]
  rw [← coef_count hp hd h1 h2 h3 h4]
  omega

#print axioms generators
#print axioms lower_count
end
end RA17.Bands
