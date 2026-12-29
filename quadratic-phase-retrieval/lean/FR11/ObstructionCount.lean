module

public import Mathlib

/-!
# A numerical obstruction for complement-invariant signings of the triples of six labels

For each pair of labels define the sum of signs of triples containing both. On a
balanced signing with the same value on complementary triples, the sum of the
squares of the 36 entries is 80. Equal row energies are therefore impossible.
-/

@[expose] public section
noncomputable section
namespace FR11.Sextic

open Finset

abbrev Label := Fin 6
abbrev Block := Finset Label
abbrev Color := Block → ℤ

def triples : Finset Block := powersetCard 3 univ

@[simp] theorem mem_triples {s : Block} : s ∈ triples ↔ s.card = 3 := by
  simp [triples]

theorem card_triples : triples.card = 20 := by
  rw [triples, card_powersetCard, card_univ, Fintype.card_fin]
  decide

theorem compl_mem {s : Block} (hs : s ∈ triples) : sᶜ ∈ triples := by
  simp [card_compl, mem_triples.mp hs]

def wt (i : Label) (s : Block) : ℤ := if i ∈ s then 1 else 0

def total (c : Color) : ℤ := ∑ s ∈ triples, c s

def row (c : Color) (i : Label) : ℤ :=
  ∑ j : Label, (∑ s ∈ triples, c s * wt i s * wt j s)^2

theorem row_neg (c : Color) (i : Label) : row (-c) i = row c i := by
  simp [row, sum_neg_distrib]

theorem sum_relabel {f g : Block → ℤ} (e : Equiv.Perm Label)
    (he : ∀ s ∈ triples, f s = g (s.map e.toEmbedding)) :
    ∑ s ∈ triples, f s = ∑ s ∈ triples, g s := by
  refine sum_bij' (fun s _ => s.map e.toEmbedding) (fun s _ => s.map e.symm.toEmbedding)
    (by simp) (by simp) ?_ ?_ he
  · intro s _
    ext
    simp only [mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]
  · intro s _
    ext
    simp only [mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]

theorem total_relabel {c c' : Color} (e : Equiv.Perm Label)
    (he : ∀ s ∈ triples, c s = c' (s.map e.toEmbedding)) : total c = total c' :=
  sum_relabel e he

theorem row_relabel {c c' : Color} (e : Equiv.Perm Label)
    (he : ∀ s ∈ triples, c s = c' (s.map e.toEmbedding)) (i : Label) :
    row c i = row c' (e i) := by
  refine sum_equiv e (by simp) ?_
  intro j _
  congr 1
  apply sum_relabel e
  intro s hs
  simp [wt, he s hs]

private theorem wt_sum (s t : Block) :
    ∑ i : Label, wt i s * wt i t = ((s ∩ t).card : ℤ) := by
  have h : ∀ i, wt i s * wt i t = (if i ∈ s ∩ t then (1 : ℤ) else 0) := by
    intro i
    by_cases hi : i ∈ s <;> simp [wt, hi]
  simp_rw [h]
  rw [sum_boole, show ({i | i ∈ s ∩ t} : Finset Label) = s ∩ t by ext; simp]

private theorem collision (s t : Block) (hs : s ∈ triples) (ht : t ∈ triples) :
    ((s ∩ t).card : ℤ)^2 + ((s ∩ tᶜ).card : ℤ)^2 =
     5 + (if s = t then 4 else 0) + (if s = tᶜ then 4 else 0) := by
  have hst := card_sdiff_add_card_inter s t
  rw [sdiff_eq_inter_compl, mem_triples.mp hs] at hst
  have eq3 (r : Block) (hr : r ∈ triples) : (s ∩ r).card = 3 ↔ s = r := by
    constructor
    · intro h
      have h₁ := eq_of_subset_of_card_le (inter_subset_left (s₁ := s) (s₂ := r))
        ((mem_triples.mp hs).trans h.symm).le
      have h₂ := eq_of_subset_of_card_le (inter_subset_right (s₁ := s) (s₂ := r))
        ((mem_triples.mp hr).trans h.symm).le
      exact h₁.symm.trans h₂
    · rintro rfl
      simpa using mem_triples.mp hs
  simp only [← eq3 t ht, ← eq3 tᶜ (compl_mem ht)]
  have h : (s ∩ t).card ≤ 3 := by omega
  interval_cases h₁ : (s ∩ t).card <;>
    have h₂ : (s ∩ tᶜ).card = 3 - (s ∩ t).card := by omega
  all_goals norm_num [h₂, h₁]

private theorem expand (c : Color) :
    ∑ i : Label, row c i =
      ∑ s ∈ triples, ∑ t ∈ triples, c s * c t * ((s ∩ t).card : ℤ)^2 := by
  unfold row
  simp only [sq, sum_mul_sum]
  have rearr (i j : Label) (s t : Block) :
      c s * wt i s * wt j s * (c t * wt i t * wt j t) =
      c s * c t * (wt i s * wt i t) * (wt j s * wt j t) := by ring
  simp_rw [rearr]
  simp_rw [sum_comm (s := (univ : Finset Label)) (t := triples)]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  simp_rw [← mul_sum, wt_sum, ← sum_mul]
  rw [← mul_sum, wt_sum]
  ring

theorem sum_rows {c : Color} (hc : ∀ s ∈ triples, c s ^ 2 = 1)
    (hp : ∀ s ∈ triples, c sᶜ = c s) (hz : total c = 0) :
    ∑ i : Label, row c i = 80 := by
  rw [expand]
  have h (s : Block) (hs : s ∈ triples) :
      2 * (∑ t ∈ triples, c s * c t * ((s ∩ t).card : ℤ)^2) = 8 := by
    have step :
        ∑ t ∈ triples, c s * c t * ((s ∩ t).card : ℤ)^2 =
        ∑ t ∈ triples, c s * c t * ((s ∩ tᶜ).card : ℤ)^2 := by
      refine sum_bij' (fun t _ => tᶜ) (fun t _ => tᶜ) (fun _ => compl_mem)
        (fun _ => compl_mem) (by simp) (by simp) ?_
      intro t ht
      rw [hp t ht, compl_compl]
    rw [two_mul]
    conv_lhs => rhs; rw [step]
    rw [← sum_add_distrib]
    have term (t : Block) (ht : t ∈ triples) :
        c s * c t * ((s ∩ t).card : ℤ)^2 + c s * c t * ((s ∩ tᶜ).card : ℤ)^2 =
        (5 * c s) * c t + (if s = t then (4 : ℤ) else 0) + (if sᶜ = t then 4 else 0) := by
      rw [← mul_add, collision s t hs ht]
      have hst : s = tᶜ ↔ sᶜ = t := by rw [← compl_inj_iff (x := s) (y := tᶜ), compl_compl]
      simp only [hst]
      have h1 := hc s hs
      have h2 := hp s hs
      split_ifs <;> first | subst t; rw [h2]; nlinarith | subst t; nlinarith | ring
    rw [sum_congr rfl term, sum_add_distrib, sum_add_distrib, ← mul_sum]
    unfold total at hz
    simp [hz, hs, compl_mem hs]
  have hh := sum_congr (s₁ := triples) (s₂ := triples) rfl h
  rw [← mul_sum, sum_const, card_triples] at hh
  norm_num [nsmul_eq_mul] at hh
  omega

theorem unequal_rows {c : Color} (hc : ∀ s ∈ triples, c s ^ 2 = 1)
    (hp : ∀ s ∈ triples, c sᶜ = c s) (hz : total c = 0)
    (h : ∀ i j, row c i = row c j) : False := by
  have d := sum_rows hc hp hz
  rw [sum_congr rfl (fun i _ => h i 0), sum_const, card_univ, Fintype.card_fin] at d
  norm_num [nsmul_eq_mul] at d
  omega

end FR11.Sextic
