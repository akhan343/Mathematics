module
public import TR31.CubeAnchorDelete

/-!
# Exact mixed interpolation in degree three at dimensions 5 modulo 9

The trace uses 1 + 9 binom(t+1,2) full frames and t+1 partial frames.
At two cuts, the symmetric and asymmetric branches are interleaved.
Only one group of full tags increases in each width-two step.
-/

@[expose] public section
namespace TR31.CubeAnchor

def cuts (t : ℕ) := if t ≤ 2 then 9*t else 20

theorem cuts_mono : Monotone cuts := by
  intro i j h
  unfold cuts
  split_ifs <;> omega

def full (t : ℕ) := 1 + 9 * (t+1).choose 2

theorem full_step (t : ℕ) : full (t+1) = full t + 9*(t+1) := by
  unfold full
  rw [Nat.choose_succ_succ' (t+1) 1, Nat.choose_one_right]
  ring

def delta (n : ℕ) := 9*n.choose 2 + 36*n + 84

lemma rows_step (n : ℕ) : (n+9).choose 3 = n.choose 3 + delta n := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,delta,show Nat.choose 9 3 = 84 by decide,
    show Nat.choose 9 2 = 36 by decide]
  ring

lemma delta_step (n : ℕ) : delta (n+9) = delta n + 81*(n+8) := by
  unfold delta
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,show Nat.choose 9 2 = 36 by decide]
  ring

def pair (x y : ℕ) (q : Fin 4) := if q = 0 then x else if q = 1 then y else 0

def oneCounts (t : ℕ) : Counts :=
  fun i => if i = 0 then pair (9*(t+1)) 1 else pair (full t) (t+1)

def twoCounts (m : ℕ) (asym : Bool) : Counts :=
  fun i => if i = 0 then pair 9 0
    else if i = 1 then pair (m+(if asym then 2 else 4)) 1
    else pair (m+(if asym then 6 else 4)) 1

def threeCounts (left : Bool) : Counts :=
  fun i => if i = 3 then pair 9 0 else if i = (if left then 1 else 2) then pair 4 0
    else pair 0 0

def zeroTest (t : ℕ) := W cuts 0 (9*t+5) (traceCounts (full t) (t+1)) ((9*t+5).choose 3)
def oneTest (t : ℕ) := W cuts 1 (9*t+5+9) (oneCounts t) (delta (9*t+5))
def twoTest (m : ℕ) (asym : Bool) :=
  W cuts 2 (m+18) (twoCounts m asym) (81*(m+8))
def threeTest (left : Bool) := W cuts 3 20 (threeCounts left) 162

structure Bases : Prop where
  zero : zeroTest 0
  one : oneTest 0
  two : ∀ m, m < 2 → ∀ b, twoTest m b
  three : ∀ b, threeTest b

lemma two_step (m : ℕ) (b : Bool) (c : twoTest m b) (d : threeTest b) :
    twoTest (m+2) (!b) := by
  have e : W cuts 3 (m+18+2) (threeCounts b) 162 :=
    W.extend d (by omega) (fun _ _ _ => le_rfl)
  have g := glue (a := twoCounts m b) (h := 2) (k := 2) cuts_mono rfl rfl
    (fun t ht q _ _ => by omega)
    (fun q => rfl) c e
  unfold twoTest
  rw [show 81*(m+2+8) = 81*(m+8)+162 by ring]
  apply g.extend (by omega)
  intro t ht q
  interval_cases t <;> cases b <;> simp [threeCounts,twoCounts,pair] <;>
    split_ifs <;> omega

lemma one_step (t : ℕ) (b : oneTest t) (c : twoTest (9*t+5) false) : oneTest (t+1) := by
  have g := glue (a := oneCounts t) (b := twoCounts (9*t+5) false)
    (h := 1) (k := 9) (n := 9*t+5+9) cuts_mono rfl rfl
    (by
      intro i hi q hq hh
      have eq : q = 3 := by omega
      interval_cases i <;> simp [twoCounts,eq,pair])
    (by intro q; simp [twoCounts,oneCounts,pair]; split_ifs <;> omega) b c
  unfold oneTest
  rw [show 9*(t+1)+5=9*t+5+9 by ring,delta_step]
  apply g.extend le_rfl
  intro j hj q
  interval_cases j <;> simp [oneCounts,twoCounts,pair,full_step] <;>
    split_ifs <;> omega

lemma zero_step (t : ℕ) (a : zeroTest t) (b : oneTest t) : zeroTest (t+1) := by
  have g := glue (a := traceCounts (full t) (t+1)) (b := oneCounts t)
    (h := 0) (k := 9) (n := 9*t+5) cuts_mono rfl rfl
    (by intros; unfold oneCounts; split_ifs <;> simp [pair] <;> split_ifs <;> omega)
    (fun _ => rfl) a b
  unfold zeroTest
  rw [show 9*(t+1)+5=9*t+5+9 by ring,rows_step]
  apply g.extend le_rfl
  intro j hj q
  interval_cases j
  simp [traceCounts,oneCounts,pair,full_step]
  split_ifs <;> omega

theorem all_two (base : Bases) (m : ℕ) (b : Bool) : twoTest m b := by
  induction m using Nat.strong_induction_on generalizing b with
  | ind m ih =>
    by_cases h : m < 2
    · exact base.two m h b
    obtain ⟨k,rfl⟩ : ∃ k,m=k+2 := ⟨m-2,by omega⟩
    simpa using two_step k (!b) (ih k (by omega) (!b)) (base.three (!b))

theorem all_one (base : Bases) (t : ℕ) : oneTest t := by
  induction t with
  | zero => exact base.one
  | succ t ih => exact one_step t ih (all_two base _ false)

theorem all_zero (base : Bases) (t : ℕ) : zeroTest t := by
  induction t with
  | zero => exact base.zero
  | succ t ih => exact zero_step t ih (all_one base _)

theorem anchor (base : Bases) (e : ℕ → ℕ) (t : ℕ) :
    W e 0 (9*t+5) (traceCounts (full t) (t+1)) ((9*t+5).choose 3) := by
  obtain ⟨r,c,hr,hc,x,hx⟩ := all_zero base t
  have ht (j) : (c j).t = 0 := Nat.eq_zero_of_le_zero (hc j).1
  have hq (j) : ¬2 ≤ (c j).q.val := fun h => by have := (hc j).2.2.2.2.2 h; omega
  refine ⟨r,c,fun i => ⟨(hr i).1,(hr i).2.1,by intros; omega⟩,
    fun j => ⟨(hc j).1,(hc j).2.1,(hc j).2.2.1,by simp [ht j],
      (hc j).2.2.2.2.1, fun h => False.elim (hq j h)⟩,x,?_⟩
  suffices mat e x r c = mat cuts x r c by rwa [this]
  ext i j
  have hem (e : ℕ → ℕ) (i : ℕ) : ¬Split.InBlock e 0 i := by simp [Split.InBlock]
  simp [mat,entry,ht j,hq j,hem]

#print axioms anchor
end TR31.CubeAnchor
