module
public import SP03.SymAffineNextFullLink
public import SP03.SymAffineHighSteps

/-! The first five multipliers have only retained and commuted products.
Every later product is retained, commuted, of degree at most three, or
one of the exact projections just established. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.Next.Full
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber SymHidden MvPolynomial
open _root_.SP03.SymmetricCut.Compressed.Pencil
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

abbrev span4 := listSpan k (image ∘ four)

def suffixTest (pivs : Keys) (j : ℕ) :=
  Third.kept j == decode 4 (pivs (p+(1421+j)))

def target (i j : ℕ) : ℕ :=
  if i=0 ∧ j<379 then 1042+j else if i=1 ∧ j<328 then 714+j else
  if i=2 ∧ j<280 then 434+j else if i=3 ∧ j<235 then 199+j else
  if i=4 ∧ j<193 then 6+j else if i=5 ∧ j<154 then j-148 else h

def earlier (i : Fin 11) : List Var → Bool
  | [] => false
  | a::l => decide (a.val < 9 ∧ a.val < i.val ∧ l.length ≤ 2)

def edgeTest (pivs : Keys) (s : ℕ) :=
  let i : Fin 11 := ⟨s/433%11,by omega⟩
  let j := s%433
  let l := Third.kept j
  let d := target i.val j
  if j < count4 i then true else if l.length ≤ 2 then true
  else if d < h then (Marked.anchor i :: l) == decode 4 (pivs (p+d))
  else earlier i l

theorem short {l : List Var} {d : ℕ} (hl : l.length ≤ d) : image (word l) ∈ sector d :=
  ⟨_,F_mono q hl (prod_in q l),congrArg π (word_read l).symm⟩

variable {pivs : Keys}
    (ok : between 0 h (named pivs))
    (old : between 0 433 (suffixTest pivs))
    (edge : between 0 (11*433) (edgeTest pivs))

include ok in
theorem retained (i : ℕ) (hi : i < h) : value pivs (p+i) ∈ span4 := by
  rw [value,← beq_iff_eq.mp (ok i (Nat.zero_le _) hi)]
  exact in_list k (image ∘ four) ⟨i,hi⟩

include ok old in
theorem up : sector 3 ≤ span4 := by
  refine third_cover.trans (list_le ?_)
  intro j
  have e := beq_iff_eq.mp (old j.val (Nat.zero_le _) j.isLt)
  rw [Function.comp_apply,three,e]
  exact retained ok _ (by unfold h;omega)

theorem earlier_ok {i : Fin 11} {l : List Var} (e : earlier i l = true) :
    ∃ r < i, ∃ z ∈ sector 2, image (word l) = g r * z := by
  cases l with
  | nil => contradiction
  | cons a l =>
    rw [earlier,decide_eq_true_eq] at e
    let r : Fin 11 := ⟨a.val,by omega⟩
    have v : Marked.anchor r = a :=
      Fin.ext (by simp only [Marked.anchor,r]; split <;> omega)
    refine ⟨r,e.2.1,_,short e.2.2,?_⟩
    rw [← v]
    exact High.anchor_image r (word l)

include ok old edge in
theorem span (act : ∀ (i : Fin 11) (j : Fin 433), j.val < count4 i →
    image (X (Marked.anchor i) * three j) ∈ span4) :
    sector 4 ≤ span4 := by
  have prev : step g (sector 2) ≤ sector 3 := (recurrence 0).ge
  refine (advance 1).trans (High.commute (up ok old) third_cover prev ?_)
  intro i j
  rw [Function.comp_apply]
  have e := edge (i.val*433+j.val) (Nat.zero_le _) (by omega)
  simp only [edgeTest,show (i.val*433+j.val)/433=i.val by omega,
    show (i.val*433+j.val)%433=j.val by omega,
    show (⟨i.val%11,by omega⟩ : Fin 11)=i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at e
  split_ifs at e with a b c
  · left
    rw [← High.anchor_image]
    exact act i j a
  · exact Or.inl (up ok old (prev (step_times (short b) i)))
  · left
    rw [← High.anchor_image]
    change image (word (Marked.anchor i :: Third.kept j.val)) ∈ span4
    rw [beq_iff_eq.mp e]
    exact retained ok _ c
  exact Or.inr (earlier_ok e)

#print axioms span
end SP03.SymAffine.Next.Full
end
