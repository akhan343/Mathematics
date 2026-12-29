module
public import TR31.Bridge4Geometry

/-! # Arithmetic sweep allowing one more cut in each cubic residual -/
@[expose] public section
namespace TR31.Bridge4
open FourBlock
open Forest.Quartic (Inputs)
open Opening4 (lw rwgt read counts rightOK check_right lines lw_eq rwgt_eq)

variable {s : State} {c : Cut} {d : ℕ}

def testSplit (m u w e z t h l y : ℕ) : Bool :=
  let n := m-1
  decide (12 ≤ n ∧ 0<t ∧ 0<h ∧ l≤e ∧ 0<y ∧ 2*y≤e-l ∧
    rwgt m u w e z t h ≤ Layered.fast m 3 ∧
    weight (cubicSizes n u w e h t l y) + weight (binarySizes n u w t l y)+z =
      rwgt m u w e z t h) &&
    promote 3 n 8 (cubicSizes n u w e h t l y) && threshold 2 n (binarySizes n u w t l y)

def alternate (m u w e z t h : ℕ) : Bool :=
  let q := Layered.fast (m-1) 2 - 3*u - w - 2*t
  let y := 6 + q%3
  testSplit m u w e z t h ((q-y)/3) y

def initial (s : State) (c : Cut) (drop : ℕ) : Bool :=
  decide (13 ≤ s.n ∧ c.1 ≤ s.A ∧ c.2.1 ≤ s.B ∧ 2*c.2.2 ≤ c.2.1) &&
    (rightOK (s.n-1) c.1 (c.2.1-2*c.2.2) (s.A-c.1) (s.B-c.2.1-drop) c.2.2 s.h ||
     alternate (s.n-1) c.1 (c.2.1-2*c.2.2) (s.A-c.1) (s.B-c.2.1-drop) c.2.2 s.h)

def ok (s : State) (c : Cut) : Bool :=
  initial s c 0 && decide (lw s ≤ Layered.fast s.n 4 ∧
    lw (next s c) + counts s c 0 + s.f = lw s)

def sweep : State → List ℕ → Bool
  | s, [] => decide (12 ≤ s.n) && threshold 4 s.n (ls s)
  | s, j :: js => ok s (read j) && sweep (next s (read j)) js

lemma testSplit_sound (inp : Inputs) {m u w e z t h l y : ℕ}
    (hc : testSplit m u w e z t h l y) : (R m u w e z t h).Independent := by
  simp only [testSplit,Bool.and_eq_true,decide_eq_true_eq,Layered.fast_eq,
    rwgt_eq,← weight_R] at hc
  obtain ⟨⟨⟨hn,ht,hh,hl,hy,he,hm,hw⟩,h₁⟩,h₂⟩ := hc
  obtain _|n := m
  · omega
  apply Node.Independent.restore _ (show 3 ≤ n+1 by omega) hm
  rw [Nat.add_sub_cancel,← cubic_sizes (by omega)] at hw
  have hl' := promoted (n:=n) inp hn h₁
  have hr' := arithmetic_prefix (binary_valid (n:=n) (u:=u) (w:=w) (t:=t) (l:=l) (y:=y)
    (by omega)) h₂
  rw [Node.Independent,Node.lower_iff] at hl' hr' ⊢
  have H := (split (n:=n) (z:=z) (u:=u) (w:=w) hn ht hh hl hy he).good hl' hr'
  have hsum : (cubic n u w e h t l y).weight + (binary n u w t l y).weight =
      (R (n+1) u w e z t h).without.weight :=
    Nat.add_right_cancel (hw.trans (Node.weight_without _).symm)
  rw [hsum] at H
  exact H

lemma right_lower (inp : Inputs) (hc : initial s c d) :
    (rightChild s c).lower (counts s c d) := by
  have hr := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).2
  have hi := hr.elim (fun h => right inp.cubic (check_right h))
    (fun h => testSplit_sound inp h)
  rw [Node.Independent,weight_R] at hi
  rw [counts,rwgt_eq]
  exact lines d hi

lemma mix {r r' : ℕ} (hc : initial s c d)
    (hl : (L (next s c)).lower r) (hr : (rightChild s c).lower r') :
    (L s).without.lower (r+r') := by
  simp only [initial,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hn,hi,hj,hx⟩,_⟩ := hc
  rw [← split_left hn] at hl
  rw [← split_right hn] at hr
  have he : (FourBlock.split s c).axes.length = (L s).extra.length := by
    by_cases h : s.h = 0 <;> simp [FourBlock.split,L,Node.addRun,h]
  have ha : ∀ i ∈ (FourBlock.split s c).axes, i < s.n := by
    by_cases h : s.h = 0 <;> simp [FourBlock.split,h]; omega
  have hv : (L s).Valid := valid_L (by omega)
  rw [Node.lower_iff] at hl hr ⊢
  obtain ⟨n,A,B,f,h⟩ := s
  dsimp only at hn hi hj
  cases n with
  | zero => omega
  | succ n =>
    have hs := Node.split_main (p:=3) (n:=n) (t:=A) (s:=B) (b:=0) (f:=f)
      (c:=FourBlock.split ⟨n+1,A,B,f,h⟩ c) (by decide) (by omega) hi hj le_rfl hx
      (Nat.zero_le _) (Or.inr (by decide)) (Or.inl rfl) he ha hv.2.2
    exact hs.good hl hr

theorem sweep_sound (inp : Inputs) {js : List ℕ} (hc : sweep s js) :
    (L s).Independent := by
  induction js generalizing s with
  | nil =>
    rw [sweep,Bool.and_eq_true,decide_eq_true_eq,← sizes_L] at hc
    exact arithmetic_prefix (valid_L (by have := hc.1; omega)) hc.2
  | cons j js ih =>
    rw [sweep,Bool.and_eq_true,ok,Bool.and_eq_true,decide_eq_true_eq,Layered.fast_eq,
      lw_eq,lw_eq,← weight_L,← weight_L] at hc
    obtain ⟨⟨hi,hm,hw⟩,hs⟩ := hc
    have hn : 13 ≤ s.n := (of_decide_eq_true (Bool.and_eq_true_iff.mp hi).1).1
    apply Node.Independent.restore _ (show 4 ≤ s.n by omega) hm
    have H := mix hi (ih hs) (right_lower inp hi)
    have hsum : (L (next s (read j))).weight + counts s (read j) 0 = (L s).without.weight :=
      Nat.add_right_cancel (hw.trans (Node.weight_without _).symm)
    rw [hsum] at H
    exact H

theorem left_lower (inp : Inputs) {js : List ℕ} (hf : s.f = 0)
    (hc : initial s c d) (hs : sweep (next s c) js) :
    (L s).lower (lw (next s c) + counts s c d) := by
  rw [lw_eq,← weight_L]
  have hh : (L s).without = L s := by simp [L,Node.without,hf]
  conv => lhs; rw [← hh]
  exact mix hc (sweep_sound inp hs) (right_lower inp hc)

#print axioms testSplit_sound
#print axioms sweep_sound
#print axioms left_lower
end TR31.Bridge4
