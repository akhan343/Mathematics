module
public import RA18.FlagVarDual
@[expose] public section

/-! Incidence interpretation of repeated up operators. -/
noncomputable section
open Matrix Finset
namespace RA18.Volume.FlagVar
variable {ι : Type} [DecidableEq ι]

theorem up_power (x : ℝ) (k : ℕ) (f : Finset ι → ℝ) (S : Finset ι)
    (hk : k ≤ S.card) :
    (up x)^[k] f S =
      (k.factorial:ℝ) * x^k * ∑ X ∈ powersetCard (S.card-k) S, f X := by
  induction k generalizing S with
  | zero => simp
  | succ k ih =>
    let s := S.card-(k+1)
    have he (i : ι) (hi : i ∈ S) :
        (up x)^[k] f (S.erase i) =
        (k.factorial:ℝ) * x^k * ∑ X ∈ powersetCard s S with i ∉ X, f X := by
      rw [ih _ (by rw [card_erase_of_mem hi]; omega),card_erase_of_mem hi,
        show S.card-1-k=s by unfold s; omega]
      have he' : powersetCard s (S.erase i) = (powersetCard s S).filter (fun X => i ∉ X) := by
        ext X
        simp only [mem_filter,mem_powersetCard,subset_erase]
        tauto
      rw [he']
    have hh : ∑ i ∈ S, ∑ X ∈ powersetCard s S with i ∉ X, f X =
        ((k+1:ℕ):ℝ) * ∑ X ∈ powersetCard s S, f X := by
      simp only [sum_filter]
      rw [sum_comm,Finset.mul_sum]
      refine sum_congr rfl fun X hX => ?_
      obtain ⟨hx,hc⟩ := mem_powersetCard.mp hX
      rw [← sum_filter,show S.filter (fun i => i ∉ X) = S \ X by ext; simp,
        sum_const,nsmul_eq_mul,card_sdiff_of_subset hx,hc,
        show S.card-s=k+1 by unfold s; omega]
    rw [Function.iterate_succ_apply',up,sum_congr rfl he,← Finset.mul_sum,hh,
      Nat.factorial_succ,Nat.cast_mul]
    unfold s
    ring

theorem subcomplements [Fintype ι] (B J : Finset ι) (hj : J ⊆ B) (l k : ℕ)
    (hc : J.card = l) (hk : l+k ≤ B.card) (f : Finset ι → ℝ) :
    (∑ T ∈ (powersetCard (l+k) univ).filter (fun T => J ⊆ T) with T ⊆ B,
      f (B \ T)) =
    ∑ X ∈ powersetCard ((B \ J).card-k) (B \ J), f X := by
  apply sum_bij (fun T _ => B \ T)
  · intro T ht
    obtain ⟨hm,hh⟩ := mem_filter.mp ht
    obtain ⟨hT,hJ⟩ := mem_filter.mp hm
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro i hi
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun he => (mem_sdiff.mp hi).2 (hJ he)⟩
    rw [card_sdiff_of_subset hh,card_sdiff_of_subset hj,(mem_powersetCard.mp hT).2]
    omega
  · intro T ht S hs he
    simpa only [Finset.sdiff_sdiff_eq_self (mem_filter.mp ht).2,
      Finset.sdiff_sdiff_eq_self (mem_filter.mp hs).2] using congrArg (fun X => B \ X) he
  · intro X hx
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hx
    have hX := hs.trans sdiff_subset
    refine ⟨B \ X,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩,sdiff_subset⟩,Finset.sdiff_sdiff_eq_self hX⟩
    · rw [card_sdiff_of_subset hX,he,card_sdiff_of_subset hj]
      omega
    intro i hi
    exact mem_sdiff.mpr ⟨hj hi,fun hm => (mem_sdiff.mp (hs hm)).2 hi⟩
  exact fun _ _ => rfl

#print axioms up_power
#print axioms subcomplements
end RA18.Volume.FlagVar
