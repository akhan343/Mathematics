module
public import RA18.FlagVarSeparation
public import RA18.FlagsRows
@[expose] public section

/-! Finite incidence counts on the Boolean lattice. -/
noncomputable section
open Matrix Finset
namespace RA18.Volume.FlagVar
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cs {α : Type} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

omit [Fintype ι] in
theorem sdiff_sum (s : Finset ι) (l k : ℕ) (h : s.card = l+k) (f : Finset ι → ℝ) :
    ∑ T ∈ powersetCard l s, f (s \ T) = ∑ X ∈ powersetCard k s, f X := by
  apply sum_bij (fun T _ => s \ T)
  · intro T hT
    obtain ⟨ht,he⟩ := mem_powersetCard.mp hT
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset ht,h,he]; omega⟩
  · intro T hT U hU he
    simpa only [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hT).1,
      Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hU).1] using congrArg (fun W => s \ W) he
  · intro X hx
    obtain ⟨ht,he⟩ := mem_powersetCard.mp hx
    exact ⟨s \ X,mem_powersetCard.mpr ⟨sdiff_subset,
      by rw [card_sdiff_of_subset ht,h,he]; omega⟩,Finset.sdiff_sdiff_eq_self ht⟩
  exact fun _ _ => rfl

theorem supersets (s : Finset ι) (r l : ℕ) (h : s.card + l = r) :
    ((powersetCard r univ).filter (fun T => s ⊆ T)).card =
      (Fintype.card ι-s.card).choose l := by
  rw [← card_compl s,← card_powersetCard]
  apply card_bij (fun T _ => T \ s)
  · intro T ht
    obtain ⟨hm,hs⟩ := mem_filter.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2,
      by rw [card_sdiff_of_subset hs,(mem_powersetCard.mp hm).2]; omega⟩
  · intro T hT U hU he
    simpa [union_sdiff_of_subset (mem_filter.mp hT).2,
      union_sdiff_of_subset (mem_filter.mp hU).2] using congrArg (fun W => s ∪ W) he
  intro X hX
  obtain ⟨hx,he⟩ := mem_powersetCard.mp hX
  have hd : Disjoint s X := disjoint_left.mpr fun _ hi hj => mem_compl.mp (hx hj) hi
  exact ⟨s ∪ X,mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _,by rw [card_union_of_disjoint hd,he,h]⟩,subset_union_left⟩,
    union_sdiff_cancel_left hd⟩

theorem count_sdiff (r l : ℕ) (h : l ≤ r) (f : Finset ι → ℝ) :
    (∑ B ∈ powersetCard r univ, ∑ J ∈ powersetCard l B, f (B \ J)) =
    ((Fintype.card ι-(r-l)).choose l:ℝ) *
      ∑ X ∈ powersetCard (r-l) univ, f X := by
  have hs (B) (hB : B ∈ powersetCard r (univ : Finset ι)) :
      ∑ J ∈ powersetCard l B, f (B \ J) =
      ∑ X ∈ powersetCard (r-l) univ with X ⊆ B, f X := by
    rw [sdiff_sum B l (r-l) (by rw [(mem_powersetCard.mp hB).2]; omega)]
    congr 1
    ext X
    simp [and_comm]
  rw [sum_congr rfl hs]
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun X hX => ?_
  have hx := (mem_powersetCard.mp hX).2
  rw [← sum_filter,sum_const,nsmul_eq_mul,supersets X r l (by omega),hx]

theorem adjacent_sum (s : ℕ) (f : Finset ι → Finset ι → ℝ) :
    (∑ X ∈ powersetCard s univ, ∑ i ∈ Xᶜ, f X (insert i X)) =
    (∑ Y ∈ powersetCard (s+1) univ, ∑ i ∈ Y, f (Y.erase i) Y) := by
  have h (i : ι) :
      (∑ X ∈ powersetCard s univ with i ∉ X, f X (insert i X)) =
      ∑ Y ∈ powersetCard (s+1) univ with i ∈ Y, f (Y.erase i) Y := by
    apply sum_bij (fun X _ => insert i X)
    · intro X hX
      obtain ⟨hm,hi⟩ := mem_filter.mp hX
      simp [hi,(mem_powersetCard.mp hm).2]
    · intro X hX Y hY he
      simpa [(mem_filter.mp hX).2,(mem_filter.mp hY).2] using congrArg (fun S => S.erase i) he
    · intro Y hY
      obtain ⟨hm,hi⟩ := mem_filter.mp hY
      exact ⟨Y.erase i,by simp [card_erase_of_mem hi,(mem_powersetCard.mp hm).2],insert_erase hi⟩
    intro X hX
    simp [(mem_filter.mp hX).2]
  have he := sum_congr (s₁ := univ) rfl (fun i _ => h i)
  simp only [sum_filter] at he
  rw [sum_comm,sum_comm (s := univ) (t := powersetCard (s+1) univ)] at he
  simpa only [← mem_compl,sum_ite_mem,univ_inter] using he

#print axioms count_sdiff
#print axioms adjacent_sum
end RA18.Volume.FlagVar
