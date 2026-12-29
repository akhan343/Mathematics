module

public import TR31.Cubic

/-! An eight-coordinate recurrence for exterior degree four. -/
@[expose] public section
namespace TR31.Quartic
open Split Cubic

def cuts (t : ℕ) := 8*t
lemma cuts_mono : Monotone cuts := fun _ _ h => Nat.mul_le_mul_left _ h

def inc (n : ℕ) (hi : Bool) := (16*n*n+104*n+259)/64 + hi.toNat

def total (n : ℕ) (hi : Bool) : ℕ :=
  if hn : n < 12 then
    match n with
    | 4 => 1-hi.toNat
    | 5 => 1
    | 6 => 2
    | 7 => 3
    | 8 => 4
    | 9 => 6
    | 10 => 8+hi.toNat
    | 11 => 11+hi.toNat
    | _ => 0
  else total (n-8) hi + inc (n-8) hi
termination_by n
decreasing_by omega

lemma total_step (n : ℕ) (hn : 4 ≤ n) (hi : Bool) :
    total (n+8) hi = total n hi + inc n hi := by
  rw [total, dite_eq_right (by omega),Nat.add_sub_cancel]

lemma inc_step (n : ℕ) (hi : Bool) : inc (n+8) hi = inc n hi + (4*n+29) := by
  have h : 16*(n+8)*(n+8)+104*(n+8)+259 = 16*n*n+104*n+259 + 64*(4*n+29) := by ring
  unfold inc
  rw [h]
  omega

def delta (n : ℕ) := n.choose 3 * 8 + n.choose 2 * 28 + n*56 + 70
def second (n : ℕ) := n.choose 2 * 64 + 448*n + 1680

lemma rows_step (n : ℕ) : (n+8).choose 4 = n.choose 4 + delta n := by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,delta,show Nat.choose 8 4 = 70 by decide,
    show Nat.choose 8 3 = 56 by decide,show Nat.choose 8 2 = 28 by decide]
  ring

lemma delta_step (n : ℕ) : delta (n+8) = delta n + second n := by
  unfold delta second
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.add_choose_eq n 8 2,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,show Nat.choose 8 3 = 56 by decide,
    show Nat.choose 8 2 = 28 by decide]
  ring

lemma second_step (n : ℕ) : second (n+8) = second n + (512*n+5376) := by
  unfold second
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,show Nat.choose 8 2 = 28 by decide]
  ring

def target (n : ℕ) (hi : Bool) :=
  if hi then n.choose 4 else total n hi * (4*n-15)
def targetOne (m : ℕ) (hi : Bool) :=
  if hi then delta m else inc m hi*(4*m+17) + 32*total m hi
def targetTwo (m : ℕ) (hi : Bool) :=
  if hi then second m else (4*m+29)*(4*m+49) + 64*inc m hi

lemma target_step (n : ℕ) (hn : 4 ≤ n) (hi : Bool) :
    target (n+8) hi = target n hi + targetOne n hi := by
  cases hi
  · simp only [target,targetOne,Bool.false_eq_true,ite_false,total_step n hn]
    rw [show 4*(n+8)-15 = (4*n-15)+32 by omega,show 4*n+17 = (4*n-15)+32 by omega]
    ring
  · exact rows_step n

lemma one_step (m : ℕ) (hm : 4 ≤ m) (hi : Bool) :
    targetOne (m+8) hi = targetOne m hi + targetTwo m hi := by
  cases hi
  · simp only [targetOne,targetTwo,Bool.false_eq_true,ite_false,total_step m hm,inc_step]
    ring
  · exact delta_step m

lemma two_step (m : ℕ) (hi : Bool) :
    targetTwo (m+8) hi = targetTwo m hi + (512*m+5376) := by
  cases hi
  · simp only [targetTwo,Bool.false_eq_true,ite_false,inc_step]
    ring
  · exact second_step m

def A (n : ℕ) (hi : Bool) :=
  W 4 cuts 0 n (count (total n hi) 0 0 0) (target n hi)
def B (m : ℕ) (hi : Bool) :=
  W 4 cuts 1 (m+8) (count (inc m hi) (total m hi) 0 0) (targetOne m hi)
def C (m : ℕ) (hi : Bool) :=
  W 4 cuts 2 (m+16) (count (4*m+29) (inc m hi) (inc m hi) 0) (targetTwo m hi)
def D (m : ℕ) :=
  W 4 cuts 3 (m+24) (count 32 (4*m+29) (4*m+29) (4*m+29)) (512*m+5376)
def E := W 4 cuts 4 32 (count 0 32 32 32) 4096

structure Bases : Prop where
  ordinary : ∀ n : ℕ, 9 ≤ n → n < 17 → ∀ hi : Bool, A n hi
  one : ∀ m : ℕ, 4 ≤ m → m < 12 → ∀ hi : Bool, B m hi
  two : ∀ m : ℕ, m < 8 → ∀ hi : Bool, C m hi
  three : ∀ m : ℕ, m < 8 → D m
  four : E

theorem D_step (m : ℕ) (hd : D m) (he : E) : D (m+8) := by
  have he' : W 4 cuts 4 (m+24+8) (count 0 32 32 32) 4096 :=
    W.extend he (by omega) (fun _ _ => le_rfl)
  have g := glue (a := count 32 (4*m+29) (4*m+29) (4*m+29))
    (h := 3) (k := 8) cuts_mono rfl rfl rfl hd he'
  unfold D
  rw [show m+8+24 = m+24+8 by omega, show 512*(m+8)+5376 = 512*m+5376+4096 by omega]
  apply g.extend le_rfl
  intro t ht
  interval_cases t <;> simp [count] <;> omega

theorem C_step (m : ℕ) (hi : Bool) (hc : C m hi) (hd : D m) : C (m+8) hi := by
  have g := glue (a := count (4*m+29) (inc m hi) (inc m hi) 0)
    (h := 2) (k := 8) cuts_mono rfl rfl rfl hc hd
  unfold C
  rw [two_step]
  apply g.extend le_rfl
  intro t ht
  interval_cases t <;> simp [count,inc_step]; omega

theorem B_step (m : ℕ) (hm : 4 ≤ m) (hi : Bool) (hb : B m hi) (hc : C m hi) : B (m+8) hi := by
  have g := glue (a := count (inc m hi) (total m hi) 0 0)
    (h := 1) (k := 8) cuts_mono rfl rfl rfl hb hc
  unfold B
  rw [one_step m hm]
  apply g.extend le_rfl
  intro t ht
  interval_cases t <;> simp [count,inc_step,total_step m hm]

theorem A_step (n : ℕ) (hn : 4 ≤ n) (hi : Bool) (ha : A n hi) (hb : B n hi) :
    A (n+8) hi := by
  have g := glue (a := count (total n hi) 0 0 0)
    (h := 0) (k := 8) cuts_mono rfl rfl rfl ha hb
  unfold A
  rw [target_step n hn]
  apply g.extend le_rfl
  intro t ht
  interval_cases t
  simp [count,total_step n hn]

theorem all_three (base : Bases) (m : ℕ) : D m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 8
    · exact base.three m h
    · obtain ⟨k,rfl⟩ : ∃ k, m = k+8 := ⟨m-8,by omega⟩
      exact D_step k (ih k (by omega)) base.four

theorem all_two (base : Bases) (m : ℕ) (hi : Bool) : C m hi := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 8
    · exact base.two m h hi
    · obtain ⟨k,rfl⟩ : ∃ k, m = k+8 := ⟨m-8,by omega⟩
      exact C_step k hi (ih k (by omega)) (all_three base k)

theorem all_one (base : Bases) (m : ℕ) (hm : 4 ≤ m) (hi : Bool) : B m hi := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 12
    · exact base.one m hm h hi
    · obtain ⟨k,rfl⟩ : ∃ k, m = k+8 := ⟨m-8,by omega⟩
      exact B_step k (by omega) hi (ih k (by omega) (by omega)) (all_two base k hi)

theorem all_ordinary (base : Bases) (n : ℕ) (hn : 9 ≤ n) (hi : Bool) : A n hi := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 17
    · exact base.ordinary n hn h hi
    · obtain ⟨k,rfl⟩ : ∃ k, n = k+8 := ⟨n-8,by omega⟩
      exact A_step k (by omega) hi (ih k (by omega) (by omega)) (all_one base k (by omega) hi)

theorem gap_step (n : ℕ) (hn : 4 ≤ n) :
    total (n+8) true + total n false = total (n+8) false + total n true + 1 := by
  rw [total_step n hn,total_step n hn]
  simp only [inc,Bool.toNat_true,Bool.toNat_false]
  omega

end TR31.Quartic
