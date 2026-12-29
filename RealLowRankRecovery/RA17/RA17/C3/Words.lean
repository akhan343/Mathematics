module

public import RA17.C3.WordsDefs

/-!
Row and column permutations for the corank-three projection argument.

A word pair orders the rows and columns. A legal step controls the subdiagonal
and, when required, the superdiagonal. The end of each mixed pair joins the
first letters of a translated eight-letter block. The proof only checks the
small word pairs by reduction and uses induction for all lengths.
-/

@[expose] public section

namespace RA17.C3

private theorem by_blocks {P : ℕ → Prop} (seven : P 7) (nine : P 9)
    (step : ∀ n, P n → P (n + 8)) {d : ℕ} (hd : 7 ≤ d)
    (h : d % 8 = 1 ∨ d % 8 = 7) : P d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h7 : d = 7
    · exact h7 ▸ seven
    by_cases h9 : d = 9
    · exact h9 ▸ nine
    have hn : 7 ≤ d - 8 := by omega
    have ht : P (d - 8 + 8) :=
      step _ (ih (d - 8) (by omega) hn (by omega))
    rwa [show d - 8 + 8 = d by omega] at ht

private def join {m n : ℕ} (f : Fin m → Fin m) (g : Fin n → Fin n)
    (i : Fin (m + n)) : Fin (m + n) :=
  if h : i.val < m then (f ⟨i.val, h⟩).castAdd n
  else (g ⟨i.val - m, by omega⟩).natAdd m

private theorem join_inj {m n : ℕ} {f : Fin m → Fin m} {g : Fin n → Fin n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (join f g) := by
  intro i j h
  have e := congrArg Fin.val h
  unfold join at e
  split_ifs at e <;> simp only [Fin.val_castAdd, Fin.val_natAdd] at e
  · have t := hf (Fin.ext e)
    exact Fin.ext (congrArg (@Fin.val m) t)
  · omega
  · omega
  · have t := hg (Fin.ext (Nat.add_left_cancel e))
    have v := congrArg Fin.val t
    exact Fin.ext (by dsimp at v; omega)

private theorem translated {S : Finset ℕ} (m : ℕ) {a b : ℕ} (h : close S a b) :
    close S (m + a) (m + b) := by
  simpa only [close, Nat.dist_add_add_left] using h

private def Diag (S : Finset ℕ) (k : ℕ) {n : ℕ} (R C : Fin n → Fin n) : Prop :=
  Function.Injective R ∧ Function.Injective C ∧
    ∀ i : Fin n, i.val + k < n → close S (R i).val (C i).val

private theorem diag_left {m n k : ℕ} {S : Finset ℕ} {R C : Fin m → Fin m}
    {U V : Fin n → Fin n} (h : Diag S 0 R C) (h' : Diag S k U V) :
    Diag S k (join R U) (join C V) := by
  refine ⟨join_inj h.1 h'.1, join_inj h.2.1 h'.2.1, ?_⟩
  intro i hi
  unfold join
  split_ifs with he
  · exact h.2.2 ⟨i.val, he⟩ he
  · exact translated m (h'.2.2 ⟨i.val - m, by omega⟩ (by dsimp; omega))

private theorem diag_blocks {S : Finset ℕ} {k d : ℕ}
    (seven : ∃ R C : Fin 7 → Fin 7, Diag S k R C)
    (nine : ∃ R C : Fin 9 → Fin 9, Diag S k R C)
    (eight : ∃ R C : Fin 8 → Fin 8, Diag S 0 R C)
    (hd : 7 ≤ d) (h : d % 8 = 1 ∨ d % 8 = 7) :
    ∃ R C : Fin d ≃ Fin d, ∀ i : Fin d, i.val + k < d → close S (R i).val (C i).val := by
  have step (n : ℕ) (hn : ∃ R C : Fin n → Fin n, Diag S k R C) :
      ∃ R C : Fin (n + 8) → Fin (n + 8), Diag S k R C := by
    rw [Nat.add_comm n]
    obtain ⟨R, C, hRC⟩ := eight
    obtain ⟨U, V, hUV⟩ := hn
    exact ⟨_, _, diag_left hRC hUV⟩
  obtain ⟨R, C, hi, hj, hp⟩ :=
    by_blocks (P := fun n => ∃ R C : Fin n → Fin n, Diag S k R C) seven nine step hd h
  exact ⟨Equiv.ofBijective R (Finite.injective_iff_bijective.mp hi),
    Equiv.ofBijective C (Finite.injective_iff_bijective.mp hj), hp⟩

/-- The distance-four positions cover a permuted diagonal up to its last slot. -/
theorem four {d : ℕ} (hd : 7 ≤ d) (h : d % 8 = 1 ∨ d % 8 = 7) :
    ∃ R C : Fin d ≃ Fin d, ∀ i : Fin d, i.val + 1 < d → close {4} (R i).val (C i).val := by
  refine diag_blocks (k := 1) ?_ ?_ ?_ hd h
  · exact ⟨![0,1,2,6,4,5,3], ![4,5,6,2,0,1,3], by unfold Diag; decide⟩
  · exact ⟨id, ![4,5,6,7,0,1,2,3,8], by unfold Diag; decide⟩
  · exact ⟨id, ![4,5,6,7,0,1,2,3], by unfold Diag; decide⟩

/-- Using both even distances covers a whole permuted diagonal. -/
theorem two_four {d : ℕ} (hd : 7 ≤ d) (h : d % 8 = 1 ∨ d % 8 = 7) :
    ∃ R C : Fin d ≃ Fin d, ∀ i, close {2,4} (R i).val (C i).val := by
  have h7 : ∃ R C : Fin 7 → Fin 7, Diag {2,4} 0 R C :=
    ⟨id, ![2,3,0,5,6,1,4], by unfold Diag; decide⟩
  have h9 : ∃ R C : Fin 9 → Fin 9, Diag {2,4} 0 R C :=
    ⟨id, ![2,3,0,1,6,7,8,5,4], by unfold Diag; decide⟩
  have h8 : ∃ R C : Fin 8 → Fin 8, Diag {2,4} 0 R C :=
    ⟨id, ![2,3,0,1,6,7,4,5], by unfold Diag; decide⟩
  obtain ⟨R, C, ht⟩ := diag_blocks h7 h9 h8 hd h
  exact ⟨R, C, fun i => ht i i.isLt⟩

/-- List the even indices in order and then the odd indices. -/
theorem parity {d : ℕ} (hd : 7 ≤ d) (h : d % 8 = 1 ∨ d % 8 = 7) :
    ∃ R : Fin d ≃ Fin d, ∀ i j : Fin d, i.val + 1 = j.val → i.val ≠ d/2 →
      close {0,2,4} (R i).val (R j).val := by
  let f : Fin d → Fin d := fun i =>
    if hi : i.val ≤ d/2 then ⟨2*i.val, by omega⟩
    else ⟨2*i.val - d, by omega⟩
  have hf : Function.Injective f := by
    intro i j e
    have v := congrArg Fin.val e
    unfold f at v
    split_ifs at v <;> dsimp at v <;> exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  intro i j he hj
  change close {0,2,4} (f i).val (f j).val
  have e : (f i).val + 2 = (f j).val := by
    unfold f
    split_ifs <;> dsimp <;> omega
  rw [close, Nat.dist_eq_sub_of_le (by omega), show (f j).val - (f i).val = 2 by omega]
  decide


/-- The transition from a pair of row and column letters to its successor. -/
private def Step (S : Finset ℕ) (r c u v : ℕ) : Prop :=
  close S u c ∧ (S = {1,2,4} → close S r v)

private theorem step_add {S : Finset ℕ} (m : ℕ) {r c u v : ℕ} (h : Step S r c u v) :
    Step S (m + r) (m + c) (m + u) (m + v) :=
  ⟨translated m h.1, fun e => translated m (h.2 e)⟩

private def Chain (S : Finset ℕ) {n : ℕ} (R C : Fin n → Fin n) : Prop :=
  Diag S 0 R C ∧
  (∀ i j : Fin n, i.val + 1 = j.val → Step S (R i).val (C i).val (R j).val (C j).val) ∧
  (∀ i : Fin n, i.val + 1 = n → Step S (R i).val (C i).val n (n + 1))

private theorem chain_right {m : ℕ} {S : Finset ℕ} {R C : Fin m → Fin m}
    {U V : Fin 8 → Fin 8} (h : Chain S R C) (h' : Chain S U V)
    (hU : U 0 = 0) (hV : V 0 = 1) : Chain S (join R U) (join C V) := by
  refine ⟨diag_left h.1 h'.1, ?_, ?_⟩
  · intro i j hij
    unfold join
    by_cases hi : i.val < m
    · rw [dite_eq_left hi, dite_eq_left hi]
      by_cases hj : j.val < m
      · rw [dite_eq_left hj, dite_eq_left hj]
        exact h.2.1 ⟨_, hi⟩ ⟨_, hj⟩ hij
      · rw [dite_eq_right hj, dite_eq_right hj]
        have ej : ∀ hp : j.val - m < 8, (⟨j.val - m, hp⟩ : Fin 8) = 0 :=
          fun _ => Fin.ext (show j.val - m = 0 by omega)
        simp only [ej, hU, hV, Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Nat.add_zero]
        exact h.2.2 ⟨_, hi⟩ (by dsimp; omega)
    · have hj : ¬j.val < m := by omega
      rw [dite_eq_right hi, dite_eq_right hi, dite_eq_right hj, dite_eq_right hj]
      exact step_add m (h'.2.1 ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩ (by dsimp; omega))
  · intro i hi
    have him : ¬ i.val < m := by omega
    unfold join
    rw [dite_eq_right him, dite_eq_right him, Nat.add_assoc]
    exact step_add m (h'.2.2 ⟨i.val - m, by omega⟩ (by dsimp; omega))

private theorem chains {d : ℕ} {S : Finset ℕ} (hd : 7 ≤ d) (h : d % 8 = 1 ∨ d % 8 = 7)
    (seven : ∃ R C : Fin 7 → Fin 7, Chain S R C)
    (nine : ∃ R C : Fin 9 → Fin 9, Chain S R C)
    (eight : ∃ R C : Fin 8 → Fin 8, Chain S R C ∧ R 0 = 0 ∧ C 0 = 1) :
    ∃ R C : Fin d → Fin d, Chain S R C := by
  refine by_blocks (P := fun n => ∃ R C : Fin n → Fin n, Chain S R C) seven nine ?_ hd h
  rintro n ⟨R, C, hRC⟩
  obtain ⟨U, V, hUV, hU, hV⟩ := eight
  exact ⟨_, _, chain_right hRC hUV hU hV⟩

private theorem table {d : ℕ} (hd : 7 ≤ d) (h : d % 8 = 1 ∨ d % 8 = 7)
    {S : Finset ℕ} (hs : S = {1,2} ∨ S = {1,4} ∨ S = {1,2,4}) :
    ∃ R C : Fin d → Fin d, Chain S R C := by
  rcases hs with rfl | rfl | rfl
  · refine chains hd h ?_ ?_ ?_
    · exact ⟨![0,2,1,3,6,4,5], ![1,0,2,4,5,3,6], by unfold Chain Diag Step; decide⟩
    · exact ⟨![0,2,1,3,5,4,6,7,8], ![1,0,2,4,3,5,8,6,7], by unfold Chain Diag Step; decide⟩
    · exact ⟨![0,2,1,3,5,4,7,6], ![1,0,2,4,3,6,5,7], by unfold Chain Diag Step; decide⟩
  · refine chains hd h ?_ ?_ ?_
    · exact ⟨![0,2,4,1,6,3,5], ![1,3,0,5,2,4,6], by unfold Chain Diag Step; decide⟩
    · exact ⟨![0,2,4,1,6,3,8,5,7], ![1,3,0,5,2,7,4,6,8], by unfold Chain Diag Step; decide⟩
    · exact ⟨![0,2,7,5,3,1,4,6], ![1,3,6,4,2,0,5,7], by unfold Chain Diag Step; decide⟩
  · refine chains hd h ?_ ?_ ?_
    · exact ⟨![1,4,2,5,0,3,6], ![0,3,6,1,4,2,5], by unfold Chain Diag Step; decide⟩
    · exact ⟨![0,3,5,8,2,4,1,7,6], ![2,1,7,4,6,0,3,5,8], by unfold Chain Diag Step; decide⟩
    · exact ⟨![0,3,6,5,2,1,4,7], ![1,2,7,4,3,0,5,6], by unfold Chain Diag Step; decide⟩

/-- A permuted diagonal and subdiagonal for each mixed pattern. The last
pattern also covers the superdiagonal. -/
theorem mixed {d : ℕ} (hd : 7 ≤ d) (h : d % 8 = 1 ∨ d % 8 = 7)
    {S : Finset ℕ} (hs : S = {1,2} ∨ S = {1,4} ∨ S = {1,2,4}) :
    ∃ R C : Fin d ≃ Fin d,
      (∀ i, close S (R i).val (C i).val) ∧
      (∀ i j : Fin d, i.val + 1 = j.val → close S (R j).val (C i).val) ∧
      (S = {1,2,4} → ∀ i j : Fin d, i.val + 1 = j.val → close S (R i).val (C j).val) := by
  obtain ⟨R, C, ⟨hi, hj, hdiag⟩, hstep, _⟩ := table hd h hs
  exact ⟨Equiv.ofBijective R (Finite.injective_iff_bijective.mp hi),
    Equiv.ofBijective C (Finite.injective_iff_bijective.mp hj),
    fun i => hdiag i i.isLt, fun i j e => (hstep i j e).1, fun h' i j e => (hstep i j e).2 h'⟩

#print axioms mixed
#print axioms four
#print axioms two_four
#print axioms parity

end RA17.C3
