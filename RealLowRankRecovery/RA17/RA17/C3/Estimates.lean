module

public import RA17.C3.Defs
public import RA17.C3.Words

/-! Contributions of a small number of diagonals after reordering. -/
@[expose] public section
noncomputable section
namespace RA17.C3.Table
open Finset
variable {D : ℕ} (T : Finset (Z D))

def offsets := T.image off

private def number (k : ℕ) := (T.filter (fun z => off z = k)).card

private lemma count_bound (k : ℕ) :
    number T k ≤ if k ∈ offsets T then (if k = 0 then 1 else 2) else 0 := by
  by_cases hk : k ∈ offsets T
  · rw [ite_eq_left hk]
    by_cases h : k = 0
    · rw [ite_eq_left h,← card_singleton (middle D)]
      apply card_le_card
      intro z hz
      have he := (mem_filter.mp hz).2.trans h
      apply mem_singleton.mpr
      exact Fin.ext (Nat.eq_of_dist_eq_zero he)
    · rw [ite_eq_right h,← Fintype.card_bool,← card_univ]
      refine card_le_card_of_injOn (fun z => decide (z.val < D)) (fun _ _ => mem_univ _) ?_
      intro z hz w hw he
      have ha := (mem_filter.mp hz).2
      have hb := (mem_filter.mp hw).2
      simp only [off,Nat.dist] at ha hb
      change decide (z.val < D) = decide (w.val < D) at he
      apply Fin.ext
      simp at he
      omega
  · rw [ite_eq_right hk]
    have : T.filter (fun z => off z = k) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hk (mem_image.mpr ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
    simp [number,this]

lemma gain_bound :
    (∑ z ∈ T, gain (off z)) ≤ (if 0 ∈ offsets T then 2 else 0) +
      (if 1 ∈ offsets T then 4 else 0) + (if 2 ∈ offsets T then 2 else 0) +
      (if 4 ∈ offsets T then 2 else 0) := by
  have expr (t : ℕ) : gain t = 2 * (if t = 0 then 1 else 0) +
      2 * (if t = 1 then 1 else 0) + (if t = 2 then 1 else 0) +
      (if t = 4 then 1 else 0) := by
    unfold gain
    split_ifs <;> omega
  have h (k : ℕ) : (∑ z ∈ T, if off z = k then 1 else 0) = number T k := by
    rw [← sum_filter]
    simp [number]
  simp only [expr,sum_add_distrib,← mul_sum,h]
  have h0 := count_bound T 0
  have h1 := count_bound T 1
  have h2 := count_bound T 2
  have h4 := count_bound T 4
  norm_num at h0 h1 h2 h4
  split_ifs at * <;> omega

lemma only_middle (h : T ⊆ {middle D}) {k : ℕ} (hk : k ∈ offsets T) : k = 0 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
  rw [mem_singleton.mp (h hz)]
  exact Nat.dist_self D

private lemma mem_of_off (hs : ∀ z, z.rev ∈ T ↔ z ∈ T) (z : Z D)
    (ho : off z ∈ offsets T) : z ∈ T := by
  obtain ⟨w,hw,he⟩ := mem_image.mp ho
  have : z = w ∨ z = w.rev := by
    simp only [off,Nat.dist] at he
    simp only [Fin.ext_iff,Fin.val_rev]
    omega
  rcases this with rfl|rfl
  · exact hw
  · exact (hs w).mpr hw

def col (C : Perm D) : Perm D := Fin.revPerm.trans (C.symm.trans Fin.revPerm)

def zpos (D a b : ℕ) : Z D := ⟨min (D+a-b) (2*D), by omega⟩

def saved (R C : Perm D) (a b : ℕ) :=
  (band R.symm (col C) T (zpos D a b)).card - (D-2)

def total (R C : Perm D) := ∑ z, ((band R.symm (col C) T z).card - (D-2))

lemma five (hd : 7 ≤ D+1) (R C : Perm D) :
    saved T R C 0 0 + saved T R C 1 0 + saved T R C 0 1 +
    saved T R C 2 0 + saved T R C 0 2 ≤ total T R C := by
  let A : Finset (Z D) :=
    {zpos D 0 2,zpos D 2 0,zpos D 0 1,zpos D 1 0,zpos D 0 0}
  let f (z : Z D) := (band R.symm (col C) T z).card - (D-2)
  suffices he : (∑ z ∈ A, f z) = saved T R C 0 0 + saved T R C 1 0 +
      saved T R C 0 1 + saved T R C 2 0 + saved T R C 0 2 by
    rw [← he]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => Nat.zero_le _)
  unfold A
  rw [sum_insert,sum_insert,sum_insert,sum_insert,sum_singleton]
  · unfold saved f
    omega
  all_goals
    simp only [mem_insert,mem_singleton,zpos,Fin.ext_iff]
    omega

lemma line (hs : ∀ z, z.rev ∈ T ↔ z ∈ T) {R C : Perm D} {a b n : ℕ}
    (A : Finset (Fin n)) (ha : n+a ≤ D+1) (hb : n+b ≤ D+1)
    (hp : ∀ i ∈ A, ∀ x y : I D, x.val = i.val+a → y.val = i.val+b →
      close (offsets T) (R x).val (C y).val) :
    A.card - (D-2) ≤ saved T R C a b := by
  let X (i : Fin n) : I D := ⟨i.val+a, by omega⟩
  let Y (i : Fin n) : I D := ⟨i.val+b, by omega⟩
  apply Nat.sub_le_sub_right
  refine card_le_card_of_injOn (fun i => (R (X i),(C (Y i)).rev)) ?_ ?_
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · apply mem_of_off T hs
      have he : off (idx (R (X i)) (C (Y i)).rev) =
          Nat.dist (R (X i)).val (C (Y i)).val := by
        simp only [off,idx,Fin.val_rev,Nat.dist]
        omega
      rw [he]
      exact hp i hi (X i) (Y i) rfl rfl
    · change idx (R.symm (R (X i))) (col C (C (Y i)).rev) = zpos D a b
      simp [col,Fin.ext_iff,idx,X,Y,zpos,Fin.val_rev]
      omega
  · intro i _ j _ he
    have h := R.injective (congrArg Prod.fst he)
    apply Fin.ext
    exact Nat.add_right_cancel (congrArg Fin.val h : i.val+a = j.val+a)

end RA17.C3.Table
