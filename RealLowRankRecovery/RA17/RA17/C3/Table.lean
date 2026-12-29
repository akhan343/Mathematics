module

public import RA17.C3.Estimates

/-! The inequalities for the sixteen subsets of the four relevant offsets. -/
@[expose] public section
noncomputable section
namespace RA17.C3
namespace Table
open Finset
variable {D : ℕ} (T : Finset (Z D)) (hd : 7 ≤ D+1)
  (h : (D+1)%8=1 ∨ (D+1)%8=7) (hs : ∀ z, z.rev ∈ T ↔ z ∈ T)

include hs in
private lemma whole {R C : Perm D} {a b : ℕ} (n : ℕ)
    (ha : n+a ≤ D+1) (hb : n+b ≤ D+1)
    (hp : ∀ i : Fin n, ∀ x y : I D, x.val = i.val+a → y.val = i.val+b →
      close (offsets T) (R x).val (C y).val) :
    n - (D-2) ≤ saved T R C a b := by
  simpa using line T hs (R:=R) (C:=C) univ ha hb (fun i _ => hp i)

include hd hs in
lemma natural_order :
    ∃ R C : Perm D, (if 0 ∈ offsets T then 3 else 0) +
      (if 1 ∈ offsets T then 4 else 0) + (if 2 ∈ offsets T then 2 else 0) ≤
      total T R C := by
  let E : Perm D := Equiv.refl _
  refine ⟨E,E,?_⟩
  have one (k : ℕ) (hk : k ≤ 2) (hm : k ∈ offsets T) :
      3-k ≤ saved T E E k 0 ∧ 3-k ≤ saved T E E 0 k := by
    rw [show 3-k = (D+1-k)-(D-2) by omega]
    constructor
    · apply whole T hs (D+1-k) (by omega) (by omega)
      intro i x y hx hy
      have he : Nat.dist x.val y.val = k := by unfold Nat.dist; omega
      exact (he.symm ▸ hm : Nat.dist x.val y.val ∈ offsets T)
    · apply whole T hs (D+1-k) (by omega) (by omega)
      intro i x y hx hy
      have he : Nat.dist x.val y.val = k := by unfold Nat.dist; omega
      exact (he.symm ▸ hm : Nat.dist x.val y.val ∈ offsets T)
  have h0 : (if 0 ∈ offsets T then 3 else 0) ≤ saved T E E 0 0 := by
    split
    · next h => exact (one 0 (by decide) h).1
    · omega
  have h1 : (if 1 ∈ offsets T then 4 else 0) ≤ saved T E E 1 0 + saved T E E 0 1 := by
    split
    · next h => have := one 1 (by decide) h; omega
    · omega
  have h2 : (if 2 ∈ offsets T then 2 else 0) ≤ saved T E E 2 0 + saved T E E 0 2 := by
    split
    · next h => have := one 2 (by decide) h; omega
    · omega
  have := five T hd E E
  omega

include hd h hs in
lemma outer (h4 : 4 ∈ offsets T) : ∃ R C : Perm D, 2 ≤ total T R C := by
  obtain ⟨R,C,hc⟩ := four hd h
  refine ⟨R,C,?_⟩
  have h0 : D - (D-2) ≤ saved T R C 0 0 := by
    apply whole T hs D (by omega) (by omega)
    intro i x y hx hy
    rw [show y = x by apply Fin.ext; omega]
    have hsub : ({4} : Finset ℕ) ⊆ offsets T := by simpa using h4
    exact hsub (hc x (by omega))
  have := five T hd R C
  omega

include hd h hs in
lemma even_offsets (h2 : 2 ∈ offsets T) (h4 : 4 ∈ offsets T) :
    ∃ R C : Perm D, 3 ≤ total T R C := by
  obtain ⟨R,C,hc⟩ := two_four hd h
  refine ⟨R,C,?_⟩
  have h0 : D+1 - (D-2) ≤ saved T R C 0 0 := by
    apply whole T hs (D+1) (by omega) (by omega)
    intro i x y hx hy
    rw [show y = x by apply Fin.ext; omega]
    have hsub : ({2,4} : Finset ℕ) ⊆ offsets T := by simp [insert_subset_iff,h2,h4]
    exact hsub (hc x)
  have := five T hd R C
  omega

include hd h hs in
lemma reorder_parity (h0 : 0 ∈ offsets T) (h2 : 2 ∈ offsets T) (h4 : 4 ∈ offsets T) :
    ∃ R C : Perm D, 5 ≤ total T R C := by
  obtain ⟨R,hc⟩ := parity hd h
  refine ⟨R,R,?_⟩
  have hsub : ({0,2,4} : Finset ℕ) ⊆ offsets T := by simp [insert_subset_iff,h0,h2,h4]
  have e0 : D+1 - (D-2) ≤ saved T R R 0 0 := by
    apply whole T hs (D+1) (by omega) (by omega)
    intro i x y hx hy
    rw [show y = x by apply Fin.ext; omega]
    simpa [close] using h0
  let t : Fin D := ⟨(D+1)/2,by omega⟩
  let A := univ.erase t
  have hcA : A.card = D-1 := by
    simp [A,card_erase_of_mem]
  have e1 : A.card - (D-2) ≤ saved T R R 1 0 := by
    apply line T hs A (by omega) (by omega)
    intro i hi x y hx hy
    have hne : i.val ≠ (D+1)/2 := fun e => (mem_erase.mp hi).1 (Fin.ext e)
    unfold close
    rw [Nat.dist_comm]
    exact hsub (hc y x (by omega) (by omega))
  have e2 : A.card - (D-2) ≤ saved T R R 0 1 := by
    apply line T hs A (by omega) (by omega)
    intro i hi x y hx hy
    have hne : i.val ≠ (D+1)/2 := fun e => (mem_erase.mp hi).1 (Fin.ext e)
    exact hsub (hc x y (by omega) (by omega))
  have := five T hd R R
  omega

include hd h hs in
lemma reorder_mixed (S : Finset ℕ) (hsub : S ⊆ offsets T)
    (he : S = {1,2} ∨ S = {1,4} ∨ S = {1,2,4}) :
    ∃ R C : Perm D, (if S = {1,2,4} then 7 else 5) ≤ total T R C := by
  obtain ⟨R,C,hc,hf,hb⟩ := mixed hd h he
  refine ⟨R,C,?_⟩
  have h0 : D+1 - (D-2) ≤ saved T R C 0 0 := by
    apply whole T hs (D+1) (by omega) (by omega)
    intro i x y hx hy
    rw [show y = x by apply Fin.ext; omega]
    exact hsub (hc x)
  have h1 : D - (D-2) ≤ saved T R C 1 0 := by
    apply whole T hs D (by omega) (by omega)
    intro i x y hx hy
    exact hsub (hf y x (by omega))
  have := five T hd R C
  split
  · next e =>
      have h2 : D - (D-2) ≤ saved T R C 0 1 := by
        apply whole T hs D (by omega) (by omega)
        intro i x y hx hy
        exact hsub (hb e x y (by omega))
      omega
  · omega

end Table

open Table Finset

/-- Reversal pairs the original outer bands. The identity order already
covers all cases containing the middle or missing offset four. The
remaining four patterns use diagonal and adjacent entries in new orders. -/
theorem table {D : ℕ} (hd : 7 ≤ D+1) (h : (D+1)%8=1 ∨ (D+1)%8=7)
    (T : Finset (Fin (2*D+1))) (hs : ∀ z, z.rev ∈ T ↔ z ∈ T) :
    ∃ U V : Perm D, (∑ z ∈ T, gain (off z)) ≤
      (∑ z, ((band U V T z).card - (D-2))) + if T ⊆ {middle D} then 0 else 1 := by
  suffices ex : ∃ R C : Perm D, (∑ z ∈ T, gain (off z)) ≤
      total T R C + if T ⊆ {middle D} then 0 else 1 by
    obtain ⟨R,C,he⟩ := ex
    exact ⟨R.symm,col C,he⟩
  have hg := gain_bound T
  obtain ⟨R,C,hn⟩ := natural_order T hd hs
  by_cases h4 : 4 ∈ offsets T
  case neg =>
    refine ⟨R,C,?_⟩
    rw [ite_eq_right h4] at hg
    apply hg.trans
    split_ifs at * <;> omega
  have ht : ¬ T ⊆ {middle D} := fun ht => (by decide : (4:ℕ) ≠ 0) (only_middle T ht h4)
  simp only [ite_eq_right ht]
  rw [ite_eq_left h4] at hg
  by_cases h0 : 0 ∈ offsets T
  · refine ⟨R,C,?_⟩
    rw [ite_eq_left h0] at hg hn
    exact hg.trans (by omega)
  rw [ite_eq_right h0] at hg
  by_cases h1 : 1 ∈ offsets T
  · rw [ite_eq_left h1] at hg
    by_cases h2 : 2 ∈ offsets T
    · obtain ⟨P,Q,hpq⟩ := reorder_mixed T hd h hs {1,2,4}
        (by simp [insert_subset_iff,h1,h2,h4]) (Or.inr (Or.inr rfl))
      rw [ite_eq_left rfl] at hpq
      rw [ite_eq_left h2] at hg
      exact ⟨P,Q,hg.trans (by omega)⟩
    · obtain ⟨P,Q,hpq⟩ := reorder_mixed T hd h hs {1,4}
        (by simp [insert_subset_iff,h1,h4]) (Or.inr (Or.inl rfl))
      rw [ite_eq_right (by decide : ({1,4} : Finset ℕ) ≠ {1,2,4})] at hpq
      rw [ite_eq_right h2] at hg
      exact ⟨P,Q,hg.trans (by omega)⟩
  · rw [ite_eq_right h1] at hg
    by_cases h2 : 2 ∈ offsets T
    · obtain ⟨P,Q,hpq⟩ := even_offsets T hd h hs h2 h4
      rw [ite_eq_left h2] at hg
      exact ⟨P,Q,hg.trans (by omega)⟩
    · obtain ⟨P,Q,hpq⟩ := outer T hd h hs h4
      rw [ite_eq_right h2] at hg
      exact ⟨P,Q,hg.trans (by omega)⟩

#print axioms Table.gain_bound
#print axioms Table.five
#print axioms Table.line
#print axioms Table.natural_order
#print axioms Table.outer
#print axioms Table.even_offsets
#print axioms Table.reorder_parity
#print axioms Table.reorder_mixed
#print axioms table
end RA17.C3
