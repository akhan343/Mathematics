module
public import Transfer.Small
public import Transfer.Superadditive
public import Transfer.Three
public import Transfer.Compact
public import MF25.Budgets
public import MF25.Sharper
public import MF25.Gap

/-! A recurrence with a smaller search interval. It uses the certified
initial values, one Boolean for the sixth budget, and skips degree 43
at budget seven. None of its steps assumes monotonicity in the degree. -/
@[expose] public section
namespace MF25
theorem step_lower {m : ℕ} (h : 0 < m) : d m + 2 ≤ d (m+1) := by
  have e := superadditive h (show 0 < 1 by decide)
  rwa [first_six_values.2.1] at e

theorem strict_d : StrictMono d := by
  apply strictMono_nat_of_lt_succ
  intro m
  cases m with
  | zero => rw [first_six_values.1, first_six_values.2.1]; decide
  | succ m => exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (step_lower (Nat.succ_pos m))

namespace QE

def cap (m : ℕ) : ℕ :=
  if m = 7 then 44
  else if m < 10 then m*(m-1)
  else min (m*(m-1)-1) ((m-1)^2 + 1 + Nat.log 2 ((m^2+1)^2))

theorem le_cap {m : ℕ} (h : 7 ≤ m) : d m ≤ cap m := by
  unfold cap
  split
  · subst m; exact seven_upper
  split
  · exact upper_from_eight (by omega)
  exact le_min (Nat.le_sub_one_of_lt (upper_ten (by omega))) (upper_log m)

def test (m r : ℕ) : Bool :=
  if m = 7 ∧ r = 43 then false else Compact.check m r

theorem test_iff (m r : ℕ) : test m r = true ↔ Covered m r := by
  rw [test]
  split
  · rename_i h
    simp [h.1,h.2,missing43]
  · exact Compact.check_iff _ _

def scan (m L : ℕ) : ℕ :=
  L + Nat.findGreatest (fun i => test m (L+i) = true) (cap m - L)

theorem scan_eq {m L : ℕ} (hm : 7 ≤ m) (hl : L ≤ d m) : scan m L = d m := by
  have h : Nat.findGreatest (fun i => test m (L+i) = true) (cap m - L) = d m - L := by
    rw [Nat.findGreatest_eq_iff]
    refine ⟨Nat.sub_le_sub_right (le_cap hm) L,?_,?_⟩
    · intro _
      rw [Nat.add_sub_of_le hl]
      exact (test_iff _ _).mpr (maximum m).1
    · intro i hi _ he
      have := (maximum m).2 ((test_iff _ _).mp he)
      omega
  rw [scan,h,Nat.add_sub_of_le hl]

/-- One-bit formula for the exceptional sixth stage. -/
def sixth : ℕ := if Three.bit then 32 else 30

theorem sixth_eq : sixth = d 6 := by
  unfold sixth
  split
  · rename_i b; exact (Three.bit_iff.mp b).symm
  · rename_i b; exact (six_values.1.resolve_right (mt Three.bit_iff.mpr b)).symm

def recurrence : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 12
  | 5 => 20
  | 6 => sixth
  | n+7 => scan (n+7) (recurrence (n+6) + 2)

theorem recurrence_eq_d (m : ℕ) : recurrence m = d m := by
  induction m using recurrence.induct with
  | case8 n ih =>
    rw [recurrence,ih]
    exact scan_eq (by omega) (step_lower (by omega))
  | case7 => rw [recurrence]; exact sixth_eq
  | _ => rw [recurrence]; have := first_six_values; omega

#print axioms MF25.strict_d
#print axioms MF25.QE.sixth_eq
#print axioms MF25.QE.recurrence_eq_d
end QE
end MF25
