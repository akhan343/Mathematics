module
public import AC11.Path

/-! Column swaps project each link onto its mixed term. -/
@[expose] public section
namespace AC11.Path
open Finset Equiv
noncomputable section
variable {t : ℕ}

def turn (k : ℕ) (x : State t) : State t :=
  (fun b => x.1 (!b.1, if t+1 ≤ k then !b.2 else b.2),
   fun i b => x.2 i (if i.val+1 ≤ k then !b else b))

theorem turn_twice (k : ℕ) : Function.Involutive (turn (t := t) k) := by
  intro x
  apply Prod.ext
  · funext b
    simp [turn]
    split <;> simp
  · funext i b
    simp [turn]
    split <;> simp

theorem turn_T (k : ℕ) (x : State t) : T (turn k x).1 = T x.1 := by
  by_cases h : t+1 ≤ k <;> simp [turn,T,four,Fintype.sum_prod_type,h] <;> ring
theorem turn_U (k : ℕ) (x : State t) : U (turn k x).1 = -U x.1 := by
  by_cases h : t+1 ≤ k <;> simp [turn,U,four,Fintype.sum_prod_type,h,
    show bitSign true = 1 by decide,show bitSign false = -1 by decide]; ring
theorem turn_V (k : ℕ) (x : State t) :
    V (turn k x).1 = if t+1 ≤ k then -V x.1 else V x.1 := by
  by_cases h : t+1 ≤ k <;> simp [turn,V,four,Fintype.sum_prod_type,h,
    show bitSign true = 1 by decide,show bitSign false = -1 by decide]; ring
theorem turn_E (k : ℕ) (x : State t) :
    E (turn k x).1 = if t+1 ≤ k then E x.1 else -E x.1 := by
  by_cases h : t+1 ≤ k <;> simp [turn,E,four,Fintype.sum_prod_type,h,
    show bitSign true = 1 by decide,show bitSign false = -1 by decide] <;> ring

theorem turn_W (k : ℕ) (x : State t) : W (turn k x) = W x := by
  unfold W
  congr 1
  · by_cases h : t+1 ≤ k <;> simp [turn,polar,Fintype.prod_prod_type,h] <;> ring
  · apply prod_congr rfl
    intro j _
    by_cases h : j.val < k <;> simp [turn,pairedWeight,h,mul_comm]

theorem turn_pair (k : ℕ) (x : State t) (i : Fin t) :
    pairT ((turn k x).2 i) = pairT (x.2 i) := by
  by_cases h : i.val < k <;> simp [pairT,turn,h,add_comm]

theorem turn_x (k : ℕ) (x : State t) (i : Fin t) :
    pairX ((turn k x).2 i) = if i.val+1 ≤ k then -pairX (x.2 i) else pairX (x.2 i) := by
  by_cases h : i.val < k <;> simp [pairX,turn,h]

theorem turn_total (k : ℕ) (x : State t) : total (turn k x) = total x := by
  simp only [total,turn_T,turn_pair]

theorem turn_base (k : ℕ) (x : State t) (i : ℕ) : base (turn k x) i = base x i := by
  simp only [base,turn_T,turn_pair]

theorem turn_node (k : ℕ) (x : State t) (p : ℕ) :
    node (turn k x) p = if p ≤ k then -node x p else node x p := by
  simp only [node,turn_U,turn_V,turn_x]
  by_cases h : p ≤ k
  · rw [ite_eq_left h,neg_add,← sum_neg_distrib]
    congr 1
    · split_ifs <;> first | rfl | omega
    · apply sum_congr rfl
      intro j _
      split_ifs <;> first | rfl | omega
  · rw [ite_eq_right h]
    congr 1
    · split_ifs <;> first | rfl | omega
    · apply sum_congr rfl
      intro j _
      split_ifs <;> first | rfl | omega

theorem turn_rest (x : State t) : rest (turn (t+1) x) = -rest x := by
  simp [rest,turn_x,sum_neg_distrib]

theorem turn_link {k : ℕ} (x : State t) (j : Fin (t+1)) (h : j.val ≠ k) :
    link (turn k x) j = link x j := by
  simp only [link,turn_node,turn_base]
  rcases lt_or_gt_of_ne h with he|he
  · rw [ite_eq_left he.le,ite_eq_left (show j.val+1 ≤ k by omega)]
    ring
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem turn_mixed {k : ℕ} (x : State t) (j : Fin (t+1)) (h : j.val ≠ k) :
    mixed (turn k x) j = mixed x j := by
  simp only [mixed,turn_node]
  rcases lt_or_gt_of_ne h with he|he
  · rw [ite_eq_left he.le,ite_eq_left (show j.val+1 ≤ k by omega)]
    ring
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem turn_special (x : State t) (i : Fin (t+1)) :
    link x i - link (turn i.val x) i = 2*mixed x i := by
  simp [link,mixed,turn_node,turn_base]
  ring

theorem averaging (f g : State t → ℤ) (k : ℕ)
    (h : ∀ x, f x + f (turn k x) = 2*g x) : ∑ x, f x = ∑ x, g x := by
  have hi := turn_twice (t := t) k
  let e : Perm (State t) := ⟨turn k,turn k,hi,hi⟩
  have hh := sum_congr (s₁ := univ) rfl (fun x _ => h x)
  rw [sum_add_distrib,← mul_sum,show ∑ x, f (turn k x) = ∑ x, f x from Equiv.sum_comp e f] at hh
  omega

def part (s : Finset (Fin (t+1))) (x : State t) :=
  W x * (-E x.1) * total x * ∏ i, if i ∈ s then mixed x i else link x i

theorem start (t : ℕ) :
    (∑ x : State t, part ∅ x) = 2^size t * per (matrix t) := by
  rw [← raw]
  symm
  apply averaging _ _ (t+1)
  intro x
  have hl : (∏ i, link (turn (t+1) x) i) = ∏ i, link x i :=
    prod_congr rfl fun i _ => turn_link x i i.isLt.ne
  simp [part,turn_E,turn_rest,hl,turn_total,turn_W]
  ring

theorem cut (s : Finset (Fin (t+1))) (i : Fin (t+1)) (hi : i ∉ s) :
    (∑ x : State t, part s x) = ∑ x, part (insert i s) x := by
  apply averaging _ _ i.val
  intro x
  let P := ∏ j ∈ univ.erase i, if j ∈ s then mixed x j else link x j
  have h₁ (y : State t) (hy : y = x ∨ y = turn i.val x) :
      part s y = W y * (-E y.1) * total y * (link y i * P) := by
    rw [part,← mul_prod_erase _ _ (mem_univ i),ite_eq_right hi]
    congr 2
    apply prod_congr rfl
    intro j hj
    rcases hy with rfl | rfl
    · rfl
    have hn : j.val ≠ i.val := mt Fin.ext (mem_erase.mp hj).1
    rw [turn_mixed _ _ hn,turn_link _ _ hn]
  have h₂ : part (insert i s) x = W x * (-E x.1) * total x * (mixed x i * P) := by
    rw [part,← mul_prod_erase _ _ (mem_univ i),ite_eq_left (mem_insert_self _ _)]
    congr 2
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  rw [h₁ x (.inl rfl),h₁ _ (.inr rfl),h₂,turn_W,turn_E,turn_total,ite_eq_right (not_le.mpr i.isLt)]
  have hh := turn_special x i
  rw [show link (turn i.val x) i = link x i - 2*mixed x i by omega]
  ring

theorem projected (t : ℕ) :
    (∑ x : State t, W x * (-E x.1) * total x * ∏ i, mixed x i) =
    2^size t * per (matrix t) := by
  have h (s : Finset (Fin (t+1))) :
      (∑ x : State t, part s x) = 2^size t * per (matrix t) := by
    induction s using Finset.induction_on with
    | empty => exact start _
    | @insert i s hi ih => rw [← cut s i hi,ih]
  simpa [part] using h univ

end
end AC11.Path
