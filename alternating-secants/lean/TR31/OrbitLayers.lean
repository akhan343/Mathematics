module
public import TR31.OrbitEnough

/-!
# Successive thresholds for large spaces, small spaces, and lines

Add the largest spaces first, so that the rank slack for each later
space of dimension m is (m-1)(D-1), where D bounds all the dimensions.
-/
@[expose] public section
noncomputable section
namespace TR31.Stationary.General
open Module
variable {α K V : Type} [DecidableEq α] [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {X : Family α K V} {d : α → ℕ}

theorem medium (g : General X d) (S : Samples α) (b : α → ℕ) {D m : ℕ}
    (hD : ∀ a ∈ S, d a.1 ≤ D)
    (hb : ∀ a ∈ S, d a.1 ≤ m ∨ d a.1 ≤ b a.1)
    (hr : weight b S + (D-1)^2 ≤ finrank K V)
    (hs : weight d S + (m-1)*(D-1) ≤ finrank K V) :
    rank X S = weight d S := by
  by_cases hh : ∀ a ∈ S, d a.1 ≤ b a.1
  · have hw : weight d S ≤ weight b S := Finset.sum_le_sum hh
    exact g.independent S hD (by omega)
  push Not at hh
  obtain ⟨a,ha,hlt⟩ := hh
  have ha' : d a.1 ≤ m := (hb a ha).resolve_right (not_le.mpr hlt)
  have hd : (S.erase a).card < S.card := Finset.card_erase_lt_of_mem ha
  have hw := weight_insert b (Finset.notMem_erase a S)
  have he := weight_insert d (Finset.notMem_erase a S)
  rw [Finset.insert_erase ha] at hw he
  have hD' (x) (hx : x ∈ S.erase a) := hD x (Finset.mem_erase.mp hx).2
  have ih := medium g (S.erase a) b (D:=D) (m:=m)
    hD' (fun x hx => hb x (Finset.mem_erase.mp hx).2) (by omega) (by omega)
  have hp := hD a ha
  have hu := Nat.mul_le_mul_right (D-1) (show d a.1-1 ≤ m-1 by omega)
  have hu' : (d a.1-1)*D = (d a.1-1)*(D-1)+(d a.1-1) := by
    rw [← Nat.mul_succ,show (D-1).succ = D by omega]
  have hi := g.prefix (Finset.notMem_erase a S) hD' ih (by omega)
  rwa [Finset.insert_erase ha] at hi
termination_by S.card

theorem layers (g : General X d) (S : Samples α) (b c : α → ℕ) {D m : ℕ}
    (hD : ∀ a ∈ S, d a.1 ≤ D)
    (hb : ∀ a ∈ S, d a.1 ≤ m ∨ d a.1 ≤ b a.1)
    (hc : ∀ a ∈ S, d a.1 = 1 ∨ d a.1 ≤ c a.1)
    (hr : weight b S + (D-1)^2 ≤ finrank K V)
    (hs : weight c S + (m-1)*(D-1) ≤ finrank K V) :
    min (finrank K V) (weight d S) ≤ rank X S := by
  by_cases hh : ∀ a ∈ S, d a.1 ≤ c a.1
  · have hw : weight d S ≤ weight c S := Finset.sum_le_sum hh
    rw [g.medium S b hD hb hr (by omega)]
    exact min_le_right _ _
  push Not at hh
  obtain ⟨a,ha,hlt⟩ := hh
  have h1 : d a.1 = 1 := (hc a ha).resolve_right (not_le.mpr hlt)
  have hd : (S.erase a).card < S.card := Finset.card_erase_lt_of_mem ha
  have hw := weight_insert b (Finset.notMem_erase a S)
  have hw' := weight_insert c (Finset.notMem_erase a S)
  rw [Finset.insert_erase ha] at hw hw'
  have hD' (x) (hx : x ∈ S.erase a) := hD x (Finset.mem_erase.mp hx).2
  have ih := layers g (S.erase a) b c (D:=D) (m:=m)
    hD' (fun x hx => hb x (Finset.mem_erase.mp hx).2)
    (fun x hx => hc x (Finset.mem_erase.mp hx).2) (by omega) (by omega)
  have hm : rank X (S.erase a) ≤ rank X S :=
    Submodule.finrank_mono (Finset.sup_mono (Finset.erase_subset _ _))
  by_cases h : rank X (S.erase a) < finrank K V
  · have hf := g.prefix_rank (Finset.notMem_erase a S) hD' (by simpa [h1] using h)
    have he := weight_insert d (Finset.notMem_erase a S)
    rw [Finset.insert_erase ha] at he hf
    omega
  · omega
termination_by S.card

end TR31.Stationary.General

namespace TR31.Orbit
open Module Stationary Stationary.Exterior
variable {α : Type} {p n : ℕ}

theorem layers [Fintype α] (S : α → Space p n) (b c : α → ℕ) {D m : ℕ}
    (hD : ∀ a, finrank ℂ (S a) ≤ D)
    (hb : ∀ a, finrank ℂ (S a) ≤ m ∨ finrank ℂ (S a) ≤ b a)
    (hc : ∀ a, finrank ℂ (S a) = 1 ∨ finrank ℂ (S a) ≤ c a)
    (hr : (∑ a, b a) + (D-1)^2 ≤ n.choose p)
    (hs : (∑ a, c a) + (m-1)*(D-1) ≤ n.choose p) :
    Good S (min (n.choose p) (∑ a, finrank ℂ (S a))) := by
  classical
  obtain ⟨g,hg,_⟩ := shared_best S S
  refine ⟨g,?_⟩
  have h := (orbit_general (columns S)).layers (labels α) b c (D:=D) (m:=m)
    (fun a _ => by rw [columns_width]; exact hD a.1)
    (fun a _ => by rw [columns_width]; exact hb a.1)
    (fun a _ => by rw [columns_width]; exact hc a.1)
    (by rwa [weight_labels,finrank_pi,rows_card])
    (by rwa [weight_labels,finrank_pi,rows_card])
  rw [hg,best,P]
  rw [weight_labels,finrank_pi,rows_card] at h
  simpa only [columns_width] using h

#print axioms layers
end TR31.Orbit
