module
public import AC11.Pairs

/-! Sharpness of the fixed-point obstruction for the 2-adic question. -/
@[expose] public section
namespace AC11
open Finset Equiv
noncomputable section
variable {n : ℕ}

theorem exists_lead (n : ℕ) : ∃ j, pop (n-j) = level n := by
  refine ⟨deficit n,pop_full ?_⟩
  have := deficit_eq n
  have := deficit_le n
  omega

def need (n : ℕ) := Nat.find (exists_lead n)
theorem need_eq (n : ℕ) : pop (n-need n) = level n := Nat.find_spec (exists_lead n)
theorem need_le {j : ℕ} (h : pop (n-j) = level n) : need n ≤ j :=
  Nat.find_min' (exists_lead n) h
theorem need_le_deficit (n : ℕ) : need n ≤ deficit n := by
  apply need_le
  apply pop_full
  have := deficit_eq n
  have := deficit_le n
  omega

def pins (s : Finset (Fin n)) : Mat n :=
  Matrix.of fun i j => if i ∈ s ∧ i = j then 1 else 0

theorem pins_sign (s : Finset (Fin n)) : Sign (board (pins s)) := by
  intro i j
  simp only [board,pins,Matrix.of_apply]
  split <;> norm_num

theorem pins_top (s : Finset (Fin n)) : rooks (pins s) s.card = 1 := by
  rw [rooks,sum_eq_single_of_mem s (by simp)]
  · let e : ↥s ↪ Fin n := Function.Embedding.subtype _
    rw [rowRooks,sum_eq_single_of_mem e (mem_univ _)]
    · exact prod_eq_one fun i _ => by simp [pins,e,i.property]
    · intro f _ hf
      have he : ∃ i, f i ≠ (i : Fin n) := by
        by_contra! h
        exact hf (Function.Embedding.ext h)
      obtain ⟨i,hi⟩ := he
      exact prod_eq_zero (mem_univ i) (by simp [pins,Ne.symm hi])
  · intro t ht hts
    have hns : ¬ t ⊆ s :=
      fun h => hts (eq_of_subset_of_card_le h (mem_filter.mp ht).2.ge)
    obtain ⟨i,hi,his⟩ := not_subset.mp hns
    apply sum_eq_zero
    intro e _
    exact prod_eq_zero (mem_univ (⟨i,hi⟩ : ↥t)) (by simp [pins,his])

theorem pins_lead {s : Finset (Fin n)} (h : s.card = need n) : lead (pins s) = 1 := by
  rw [lead,sum_eq_single_of_mem s.card (mem_range.mpr
    (Nat.lt_succ_of_le (by simpa using s.card_le_univ)))]
  · rw [ite_eq_left_iff.mpr (by intro hn; exact (hn (h.symm ▸ need_eq n)).elim)]
    exact pins_top s
  · intro j _ hj
    split
    · next he =>
      exact rook_vanish _ s (by intro i hi c; simp [pins,hi])
        (lt_of_le_of_ne (h.le.trans (need_le he)) (Ne.symm hj))
    · rfl

theorem pins_sharp {s : Finset (Fin n)} (h : s.card = need n) : Sharp (board (pins s)) := by
  have hh := parity (pins s)
  rw [pins_lead h,mul_one] at hh
  intro hd
  have hl : 2*q n ≤ q n := Int.le_of_dvd (q_pos n) (by
    simpa only [sub_sub_cancel] using dvd_sub hd hh)
  have := q_pos n
  omega

/-- The nonfixed row pairs may be prescribed in advance. -/
theorem paired_completion {τ : Perm (Fin n)} (ht : Function.Involutive τ)
    {A : Mat n} (ha : Sign A) (hp : paired A τ) (h : need n ≤ (fixed τ).card) :
    ∃ M : Mat n, Sign M ∧ Sharp M ∧ paired M τ ∧
      ∀ i, τ i ≠ i → ∀ j, M i j = A i j := by
  obtain ⟨s,hs,hsn⟩ := exists_subset_card_eq h
  let T := board (pins s)
  have ht0 (i : Fin n) (hi : τ i ≠ i) (j : Fin n) : T i j = 1 := by
    have hn : i ∉ s := fun hh => hi (mem_filter.mp (hs hh)).2
    simp [T,board,pins,hn]
  have pt : paired T τ := by
    intro i j
    by_cases hi : τ i = i
    · rw [hi]
    rw [ht0 i hi,ht0 (τ i) (by rw [ht i]; exact Ne.symm hi)]
  let M : Mat n := Matrix.of fun i j => if τ i = i then T i j else A i j
  have sm : Sign M := by
    intro i j
    simp only [M,Matrix.of_apply]
    split <;> first | exact ha i j | exact pins_sign s i j
  have pm : paired M τ := by
    intro i j
    simp only [M,Matrix.of_apply,ht i,eq_comm (a := i) (b := τ i),hp i,pt i]
  refine ⟨M,sm,?_,pm,by intro i hi j; simp [M,hi]⟩
  have hc := pair_invariance (pins_sign s) sm ht pt pm (by intro i hi j; simp [M,hi,T])
  intro hd
  exact pins_sharp hsn (by simpa only [sub_add_cancel] using dvd_add hc hd)

theorem pairing_criterion {τ : Perm (Fin n)} (ht : Function.Involutive τ) :
    (∃ A : Mat n, Sign A ∧ Sharp A ∧ paired A τ) ↔ need n ≤ (fixed τ).card := by
  constructor
  · rintro ⟨A,ha,hs,hp⟩
    obtain ⟨j,hj,he⟩ := fixed_obstruction ha hs ht hp
    exact (need_le he).trans hj
  · intro h
    let A : Mat n := Matrix.of fun _ _ => 1
    obtain ⟨M,hm,hs,hp,_⟩ := paired_completion ht (A := A) (fun _ _ => .inl rfl)
      (fun _ _ => rfl) h
    exact ⟨M,hm,hs,hp⟩

end
end AC11
