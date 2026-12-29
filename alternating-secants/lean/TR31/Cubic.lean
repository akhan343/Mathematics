module

public import TR31.Split
public import Mathlib.Data.Nat.Choose.Vandermonde

/-! Degree three. All dimensions are vector-space dimensions.
The only finite rank tests needed by the induction are displayed in `Bases`. -/

@[expose] public section
namespace TR31.Cubic
open Split

def cuts (t : ℕ) := min (27*t) 60

lemma cuts_mono : Monotone cuts := by
  intro x y h
  unfold cuts
  omega

def count (a b c d : ℕ) (t : ℕ) :=
  if t = 0 then a else if t = 1 then b else if t = 2 then c else d

def low (n : ℕ) := (9*n*n + 10 - 3*n)/162

lemma low_step (n : ℕ) : low (n+27) = low n + (3*n+40) := by
  have ha : 3*n ≤ 9*n*n + 10 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) n]
  have h : 9*(n+27)*(n+27)+10 = 9*n*n+10+3*27+162*(3*n+40) := by ring
  unfold low
  rw [h]
  omega

def delta (n : ℕ) := n.choose 2 * 27 + 351*n + 2925

lemma rows_step (n : ℕ) : (n+27).choose 3 = n.choose 3 + delta n := by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,delta,show Nat.choose 27 3 = 2925 by decide,
    show Nat.choose 27 2 = 351 by decide]
  ring

lemma delta_step (n : ℕ) : delta (n+27) = delta n + 729*(n+26) := by
  unfold delta
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,show Nat.choose 27 2 = 351 by decide]
  ring

def goal (n : ℕ) (hi : Bool) :=
  if hi then n.choose 3 else low n * (3*n-8)

def first (m : ℕ) (hi : Bool) :=
  if hi then delta m else (3*m+40)*(3*m+73) + 81*low m

lemma goal_step (n : ℕ) (hn : 3 ≤ n) (hi : Bool) :
    goal (n+27) hi = goal n hi + first n hi := by
  cases hi
  · simp only [goal,first,Bool.false_eq_true,ite_false,low_step]
    rw [show 3*(n+27)-8 = (3*n-8)+81 by omega, show 3*n+73 = (3*n-8)+81 by omega]
    ring
  · exact rows_step n

lemma first_step (m : ℕ) (hi : Bool) :
    first (m+27) hi = first m hi + 729*(m+26) := by
  cases hi
  · simp only [first,Bool.false_eq_true,ite_false,low_step]
    ring
  · exact delta_step m

def A (n : ℕ) (hi : Bool) :=
  W 3 cuts 0 n (count (low n + hi.toNat) 0 0 0) (goal n hi)
def B (m : ℕ) (hi : Bool) :=
  W 3 cuts 1 (m+27) (count (3*m+40) (low m + hi.toNat) 0 0) (first m hi)
def C (m : ℕ) :=
  W 3 cuts 2 (m+54) (count 81 (3*m+40) (3*m+40) 0) (729*(m+26))
def D :=
  W 3 cuts 3 60 (count 0 18 18 81) 4374

/-- 54 ordinary, 54 one-block, 6 two-block and one three-block minor. -/
structure Bases : Prop where
  ordinary : ∀ n : ℕ, 10 ≤ n → n < 37 → ∀ hi : Bool, A n hi
  one : ∀ m : ℕ, 3 ≤ m → m < 30 → ∀ hi : Bool, B m hi
  two : ∀ m : ℕ, m < 6 → C m
  three : D

theorem C_step (m : ℕ) (hc : C m) (hd : D) : C (m+6) := by
  have hd' : W 3 cuts 3 (m+54+6) (count 0 18 18 81) 4374 :=
    W.extend hd (by omega) (fun _ _ => le_rfl)
  have g := glue (a := count 81 (3*m+40) (3*m+40) 0)
    (h := 2) (k := 6) cuts_mono rfl rfl rfl hc hd'
  unfold C
  rw [show m+6+54 = m+54+6 by omega, show 729*(m+6+26) = 729*(m+26)+4374 by omega]
  apply g.extend le_rfl
  intro t ht
  interval_cases t <;> simp [count] <;> omega

theorem B_step (m : ℕ) (hi : Bool) (hb : B m hi) (hc : C m) : B (m+27) hi := by
  have g := glue (a := count (3*m+40) (low m + hi.toNat) 0 0)
    (h := 1) (k := 27) cuts_mono rfl rfl rfl hb hc
  unfold B
  rw [first_step]
  apply g.extend le_rfl
  intro t ht
  interval_cases t <;> simp [count,low_step] <;> omega

theorem A_step (n : ℕ) (hn : 3 ≤ n) (hi : Bool) (ha : A n hi) (hb : B n hi) :
    A (n+27) hi := by
  have g := glue (a := count (low n + hi.toNat) 0 0 0)
    (h := 0) (k := 27) cuts_mono rfl rfl rfl ha hb
  unfold A
  rw [goal_step n hn]
  apply g.extend le_rfl
  intro t ht
  interval_cases t; simp [count,low_step]; omega

theorem all_two (base : Bases) (m : ℕ) : C m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 6
    · exact base.two m h
    · obtain ⟨k,rfl⟩ : ∃ k, m = k+6 := ⟨m-6,by omega⟩
      exact C_step k (ih k (by omega)) base.three

theorem all_one (base : Bases) (m : ℕ) (hm : 3 ≤ m) (hi : Bool) : B m hi := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 30
    · exact base.one m hm h hi
    · obtain ⟨k,rfl⟩ : ∃ k, m = k+27 := ⟨m-27,by omega⟩
      exact B_step k hi (ih k (by omega) (by omega)) (all_two base k)

theorem all_ordinary (base : Bases) (n : ℕ) (hn : 10 ≤ n) (hi : Bool) : A n hi := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 37
    · exact base.ordinary n hn h hi
    · obtain ⟨k,rfl⟩ : ∃ k, n = k+27 := ⟨n-27,by omega⟩
      exact A_step k (by omega) hi (ih k (by omega) (by omega)) (all_one base k (by omega) hi)

end TR31.Cubic
