module
public import TR31.Orbit

/-! # Reserving freely chosen lines in a list of exterior-power translates -/
@[expose] public section
noncomputable section
namespace TR31.Stationary.General
open Module
variable {α K V : Type} [DecidableEq α] [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {X : Family α K V} {d : α → ℕ}

theorem reserve (g : General X d) (S : Samples α) (c : α → ℕ) {D : ℕ}
    (hc : ∀ a ∈ S, d a.1 = 1 ∨ d a.1 ≤ c a.1)
    (hD : ∀ a ∈ S, d a.1 ≤ D)
    (hr : weight c S + D^2 ≤ finrank K V) :
    min (finrank K V) (weight d S) ≤ rank X S := by
  by_cases hs : ∀ a ∈ S, d a.1 ≤ c a.1
  · have hw : weight d S ≤ weight c S := Finset.sum_le_sum hs
    have he : (D-1)^2 ≤ D^2 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
    rw [g.independent S hD (by omega)]
    exact min_le_right _ _
  push Not at hs
  obtain ⟨a,ha,hlt⟩ := hs
  have h1 : d a.1 = 1 := (hc a ha).resolve_right (not_le.mpr hlt)
  have hd : (S.erase a).card < S.card := Finset.card_erase_lt_of_mem ha
  have hw := weight_insert c (Finset.notMem_erase a S)
  rw [Finset.insert_erase ha] at hw
  have ih := reserve g (S.erase a) c (D:=D)
    (fun x hx => hc x (Finset.mem_erase.mp hx).2)
    (fun x hx => hD x (Finset.mem_erase.mp hx).2) (by omega)
  have hm : rank X (S.erase a) ≤ rank X S :=
    Submodule.finrank_mono (Finset.sup_mono (Finset.erase_subset _ _))
  by_cases h : rank X (S.erase a) < finrank K V
  · have hf := g.prefix_rank (Finset.notMem_erase a S)
      (D:=D) (fun x hx => hD x (Finset.mem_erase.mp hx).2) (by simpa [h1] using h)
    have he := weight_insert d (Finset.notMem_erase a S)
    rw [Finset.insert_erase ha] at he hf
    omega
  · omega
termination_by S.card

#print axioms reserve
end TR31.Stationary.General

namespace TR31.Orbit
open Module Stationary Stationary.Exterior
variable {α : Type} {p n : ℕ}

lemma weight_labels [Fintype α] [DecidableEq α] (d : α → ℕ) :
    weight d (labels α) = ∑ a, d a := by
  rw [weight,labels,Finset.sum_image]
  exact fun a _ b _ h => congrArg Prod.fst h

/-- One may charge zero for a line. All other spaces count in full. -/
theorem enough [Fintype α] (S : α → Space p n) (c : α → ℕ) {D : ℕ}
    (hc : ∀ a, finrank ℂ (S a) = 1 ∨ finrank ℂ (S a) ≤ c a)
    (hD : ∀ a, finrank ℂ (S a) ≤ D)
    (hr : (∑ a, c a) + D^2 ≤ n.choose p) :
    Good S (min (n.choose p) (∑ a, finrank ℂ (S a))) := by
  classical
  obtain ⟨g,hg,_⟩ := shared_best S S
  refine ⟨g,?_⟩
  have h := (orbit_general (columns S)).reserve (labels α) c (D:=D)
    (fun a _ => by rw [columns_width]; exact hc a.1)
    (fun a _ => by rw [columns_width]; exact hD a.1)
    (by rwa [weight_labels,finrank_pi,rows_card])
  rw [hg,best,P]
  rw [weight_labels,finrank_pi,rows_card] at h
  simpa only [columns_width] using h

#print axioms enough
end TR31.Orbit
