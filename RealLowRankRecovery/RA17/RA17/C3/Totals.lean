module

public import RA17.C3.Defs

/-! Count signed bands before and after permuting the coordinates. -/
@[expose] public section
namespace RA17.C3
open Finset
variable {D : ℕ}

theorem length (z : Z D) :
    (univ.filter fun x : I D × I D => idx x.1 x.2 = z).card = D+1 - off z := by
  let L := D+1 - off z
  let f (i : Fin L) : I D × I D :=
    (⟨i.val + (z.val-D), by have := i.isLt; unfold L off Nat.dist at this; omega⟩,
     ⟨min z.val D - i.val, by omega⟩)
  have h : (univ.filter fun x : I D × I D => idx x.1 x.2 = z) = univ.image f := by
    ext ⟨i,j⟩
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      have he : i.val+j.val=z.val := congrArg Fin.val h
      let t : Fin L := ⟨i.val-(z.val-D),by unfold L off Nat.dist; omega⟩
      refine ⟨t,Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;> simp only [f,t] <;> omega
    · rintro ⟨k,hk⟩
      have hi := k.isLt
      have h1 := congrArg Prod.fst hk
      have h2 := congrArg Prod.snd hk
      change (f k).1 = i at h1
      change (f k).2 = j at h2
      rw [← h1,← h2]
      unfold L off Nat.dist at hi
      apply Fin.ext
      simp only [idx,f]
      omega
  have hf : Function.Injective f := by
    intro i j h
    have he := congrArg (fun p : I D × I D => p.1.val) h
    simp only [f] at he
    exact Fin.ext (Nat.add_right_cancel he)
  rw [h,card_image_of_injective _ hf,card_univ,Fintype.card_fin]

theorem slots (T : Finset (Z D)) :
    (univ.filter fun x : I D × I D => idx x.1 x.2 ∈ T).card = ∑ z ∈ T, (D+1-off z) := by
  rw [← sum_card_fiberwise_eq_card_filter univ T (fun x : I D × I D => idx x.1 x.2)]
  exact sum_congr rfl fun z _ => length z

theorem total_slots (U V : Perm D) (T : Finset (Z D)) :
    (∑ z, (band U V T z).card) = ∑ z ∈ T, (D+1-off z) := by
  let A := univ.filter fun x : I D × I D => idx x.1 x.2 ∈ T
  have hb (z) : band U V T z =
      A.filter (fun x => idx (U x.1) (V x.2) = z) := by rw [band,show A = _ from rfl,filter_filter]
  simp_rw [hb]
  rw [sum_card_fiberwise_eq_card_filter]
  simp only [mem_univ,filter_true]
  exact slots T

theorem total_gain (D : ℕ) (hd : 7 ≤ D+1) : (∑ z : Z D, gain (off z)) = 10 := by
  let p (k : ℕ) : Z D := ⟨min (D+k) (2*D),by omega⟩
  let n (k : ℕ) : Z D := ⟨D-k,by omega⟩
  have hs (z : Z D) : gain (off z) =
      (if z = middle D then 2 else 0) +
      (if z = p 1 then 2 else 0) + (if z = n 1 then 2 else 0) +
      (if z = p 2 then 1 else 0) + (if z = n 2 then 1 else 0) +
      (if z = p 4 then 1 else 0) + (if z = n 4 then 1 else 0) := by
    simp only [gain,off,Nat.dist,Fin.ext_iff,p,n,middle]
    grind
  simp only [hs,sum_add_distrib]
  simp

theorem total_budget (hd : 7 ≤ D+1) (T : Finset (Z D)) :
    need T + (∑ z ∈ T, gain (off z)) = ∑ z ∈ T, (D+1-off z) := by
  rw [need,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  apply Nat.sub_add_cancel
  unfold gain
  split_ifs <;> omega

theorem total_need (D : ℕ) (hd : 7 ≤ D+1) : need (univ : Finset (Z D)) = (D+1)^2 - 10 := by
  have ht := total_budget hd (univ : Finset (Z D))
  rw [total_gain _ hd,← slots] at ht
  simp [I, sq] at ht ⊢
  omega

theorem cost_of_savings (hd : 7 ≤ D+1) {T : Finset (Z D)} {U V : Perm D}
    (h : (∑ z ∈ T, gain (off z)) ≤ (∑ z, ((band U V T z).card - (D-2))) +
      if T ⊆ {middle D} then 0 else 1) :
    cost U V T ≤ need T + if T ⊆ {middle D} then 0 else 1 := by
  have he : cost U V T + (∑ z, ((band U V T z).card - (D-2))) =
      ∑ z, (band U V T z).card := by
    rw [cost,← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    omega
  rw [total_slots,← total_budget hd] at he
  omega

#print axioms total_gain
#print axioms total_need
#print axioms cost_of_savings
end RA17.C3
