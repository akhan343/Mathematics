module
public import TR31.Forest
public import TR31.FourBlockStop

/-! Compact arithmetic runs for successive left children of a quartic tree. -/
@[expose] public section
namespace TR31.Forest.Quartic
open FourBlock

inductive Trail where
  | leaf (t : Tree)
  | cut (c : Node.Step) (x : Trail) (y : Tree)
  | block (s : State) (cs : List Cut) (x : Trail)
  | finish (s : State) (cs : List Cut)

abbrev Eval := Tree → Node → Bool

def ordinary (N : ℕ) : Eval := check Node.promoteCheck 4 N

def tests (eval : Eval) (N : ℕ) : Trail → Node → Bool
  | .leaf t, u => eval t u
  | .cut c x y, u => (u.valid && u.splitCheck c) &&
      (tests eval N x (u.left c) && eval y (u.right c))
  | .block s cs x, u => (decide (u=L s ∧ 12 ≤ s.n) && runCheck s cs) &&
      tests eval N x (L (tail s cs))
  | .finish s cs, u => (decide (u=L s ∧ 12 ≤ s.n ∧ s.n<N) && runCheck s cs) &&
      lCheck (tail s cs)

def test (eval : Eval) (N s A B C : ℕ) (l r : Node) (x : Trail) (y : Tree) : Bool :=
  Opening.accept 4 N s A B C l r && (tests eval N x l && eval y r)

def Cubes := ∀ n j, 12 ≤ n → secantDim 3 n j = expectedDim 3 n j

structure RunRule : Prop where
  run : ∀ {s : State} {cs : List Cut}, Cubes → runCheck s cs →
    (L (tail s cs)).Independent → (L s).Independent

structure Inputs : Prop where
  rules : Rules
  cubic : Cubes
  sweep : RunRule

theorem tests_sound (r : Inputs) {N : ℕ} (pr : Prior 4 N) {eval : Eval}
    (eq : ∀ t u, eval t u = ordinary N t u)
    {x : Trail} {u : Node} (h : tests eval N x u) : u.Valid ∧ u.Independent := by
  have step {t u} (e : eval t u) : u.Valid ∧ u.Independent := by
    rw [eq] at e
    exact sound r.rules ⟨fun hs hv ht => Node.promote hs hv ht⟩ (fun _ => pr) e
  induction x generalizing u with
  | leaf t => exact step h
  | cut c x y ih =>
    simp only [tests,Bool.and_eq_true] at h
    exact ⟨r.rules.valid h.1.1,r.rules.split (r.rules.valid h.1.1) h.1.2
      (ih h.2.1).2 (step h.2.2).2⟩
  | block s cs x ih =>
    simp only [tests,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl,hn⟩,hc⟩,hi⟩ := h
    exact ⟨valid_L (by omega),r.sweep.run r.cubic hc (ih hi).2⟩
  | finish s cs =>
    simp only [tests,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl,hn,hu⟩,hc⟩,hi⟩ := h
    have hl : 12 ≤ (tail s cs).n := by
      simp only [lCheck,Bool.and_eq_true,decide_eq_true_eq] at hi
      exact hi.1
    have hm := tail_le s cs
    have h4 := pr 4 (tail s cs).n (by decide) le_rfl (by omega) (by omega) (by omega)
    exact ⟨valid_L (by omega),r.sweep.run r.cubic hc (FourBlock.close h4 hi)⟩

theorem prove (inp : Inputs) {N s : ℕ} (pr : Prior 4 N) {eval : Eval}
    (eq : ∀ t u, eval t u = ordinary N t u)
    {A B C : ℕ} {l r : Node} {x : Trail} {y : Tree}
    (h : test eval N s A B C l r x y) : Goal 4 N s := by
  simp only [test,Bool.and_eq_true] at h
  obtain ⟨hl,hL⟩ := tests_sound inp pr eq h.2.1
  obtain ⟨hr,hR⟩ := tests_sound inp pr eq (x:=.leaf y) (u:=r) h.2.2
  exact Opening.sound h.1 hl hr hL hR

end TR31.Forest.Quartic
