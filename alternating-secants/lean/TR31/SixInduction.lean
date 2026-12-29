module

public import TR31.SixCheck

/-! A six-step bound with small, kernel-checkable minors. -/
@[expose] public section
namespace TR31.Six
open Split

lemma mono : Monotone cuts := fun _ _ h => Nat.mul_le_mul_right _ h

/-- First differences. -/
def inc (m : ℕ) (hi : Bool) := (6*m+17)/9 + hi.toNat

/-- Rank thresholds and the small auxiliary counts in the trace. -/
def threshold (n : ℕ) (hi : Bool) : ℕ :=
  if h : n < 12 then
    match n with
    | 3 => hi.toNat
    | 4 | 5 => 1
    | 6 => 2
    | 7 => 2 + 2*hi.toNat
    | 8 => 3 + hi.toNat
    | 9 => 3 + 2*hi.toNat
    | 10 => 5 + hi.toNat
    | 11 => 6 + hi.toNat
    | _ => 0
  else threshold (n-6) hi + inc (n-6) hi
termination_by n
decreasing_by omega

lemma step (n : ℕ) (hn : 3 ≤ n) (hi : Bool) :
    threshold (n+6) hi = threshold n hi + inc n hi := by
  by_cases h : 6 ≤ n
  · rw [threshold,dite_eq_right (by omega),Nat.add_sub_cancel]
  · interval_cases n <;> cases hi <;> norm_num [threshold,inc]

lemma inc_step (m : ℕ) (hi : Bool) : inc (m+6) hi = inc m hi + 4 := by
  unfold inc
  omega

def goal (n : ℕ) (hi : Bool) :=
  if hi then n.choose 3 else threshold n hi * (3*n-8)

def first (m : ℕ) (hi : Bool) :=
  if hi then 3*m*m+12*m+20 else inc m hi*(3*m+10)+18*threshold m hi

def second (m : ℕ) (hi : Bool) :=
  if hi then 180+36*m else 4*(3*m+28)+36*inc m hi

lemma rows_step (n : ℕ) : (n+6).choose 3 = n.choose 3 + (3*n*n+12*n+20) := by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,show Nat.choose 6 2 = 15 by decide,
    show Nat.choose 6 3 = 20 by decide]
  have ht : n.choose 2 * 2 + n = n*n := by
    cases n with
    | zero => decide
    | succ n =>
      rw [Nat.choose_two_right, Nat.add_sub_cancel,Nat.add_mul,one_mul]
      have hh : 2 ∣ n*n+n := by
        rw [← Nat.succ_mul]
        rcases (by omega : 2 ∣ n.succ ∨ 2 ∣ n) with h|h
        · exact dvd_mul_of_dvd_left h _
        · exact dvd_mul_of_dvd_right h _
      rw [Nat.div_mul_cancel hh]
      ring
  nlinarith

lemma goal_step (n : ℕ) (hn : 3 ≤ n) (hi : Bool) :
    goal (n+6) hi = goal n hi + first n hi := by
  cases hi
  · simp only [goal,first,Bool.false_eq_true,ite_false,step n hn]
    rw [show 3*(n+6)-8 = (3*n-8)+18 by omega,show 3*n+10 = (3*n-8)+18 by omega]
    ring
  · exact rows_step n

lemma first_step (m : ℕ) (hm : 3 ≤ m) (hi : Bool) :
    first (m+6) hi = first m hi + second m hi := by
  cases hi <;> simp [first,second,step m hm,inc_step] <;> ring

lemma second_step (m : ℕ) (hi : Bool) :
    second (m+6) hi = second m hi + 216 := by
  cases hi <;> simp [second,inc_step] <;> omega

def A (n : ℕ) (hi : Bool) :=
  W 3 cuts 0 n (counts (threshold n hi) 0) (goal n hi)
def B (m : ℕ) (hi : Bool) :=
  W 3 cuts 1 (m+6) (counts (inc m hi) (threshold m hi)) (first m hi)
def C (m : ℕ) (hi : Bool) :=
  W 3 cuts 2 (m+12) (counts 4 (inc m hi)) (second m hi)
def D := W 3 cuts 3 18 (counts 0 4) 216

lemma C_step (m : ℕ) (hi : Bool) (hc : C m hi) (hd : D) : C (m+6) hi := by
  have hd' : W 3 cuts 3 (m+12+6) (counts 0 4) 216 :=
    W.extend hd (by omega) (fun _ _ => le_rfl)
  have g := glue (a := counts 4 (inc m hi))
    (h := 2) (k := 6) mono rfl rfl rfl hc hd'
  unfold C
  rw [second_step]
  apply g.extend le_rfl
  intro t ht
  simp only [counts,inc_step]
  split <;> omega

lemma B_step (m : ℕ) (hm : 3 ≤ m) (hi : Bool) (hb : B m hi) (hc : C m hi) : B (m+6) hi := by
  have g := glue (a := counts (inc m hi) (threshold m hi))
    (h := 1) (k := 6) mono rfl rfl rfl hb hc
  unfold B
  rw [first_step m hm]
  apply g.extend le_rfl
  intro t ht
  simp only [counts,step m hm,inc_step]
  split <;> omega

lemma A_step (m : ℕ) (hm : 3 ≤ m) (hi : Bool) (ha : A m hi) (hb : B m hi) : A (m+6) hi := by
  have g := glue (a := counts (threshold m hi) 0)
    (h := 0) (k := 6) mono rfl rfl rfl ha hb
  unfold A
  rw [goal_step m hm]
  apply g.extend le_rfl
  intro t ht
  simp [counts, Nat.eq_zero_of_le_zero ht,step m hm]

lemma endpoint {n : ℕ} (hn : 6 ≤ n) (hl : A n false) (hu : A n true) (s : ℕ)
    (hs : s ≤ threshold n false ∨ threshold n true ≤ s) :
    secantDim 3 n s = expectedDim 3 n s := by
  rw [secantDim_eq_secRank]
  suffices secRank 3 n s = expectedDim 3 n s by exact_mod_cast this
  refine le_antisymm (secRank_le_expected _ _ _ (by decide) (by omega)) ?_
  rcases hs with h | h
  · have hd : 3*n-8 = 3*(n-3)+1 := by omega
    have hi : threshold n false * (3*(n-3)+1) ≤ secRank 3 n (threshold n false) := by
      simpa [secRank,counts,goal,hd] using! W.lower hl
    rw [secRank_of_independent 3 n _ _ (secRank_one 3 n (by decide) (by omega)).le hi h]
    exact min_le_right _ _
  · have hf : n.choose 3 ≤ secRank 3 n (threshold n true) := by
      simpa [secRank,counts,goal] using! W.lower hu
    rw [secRank_of_filling 3 n _ hf h]
    exact min_le_left _ _

end TR31.Six
