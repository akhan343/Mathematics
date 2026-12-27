module
public import MF25.Validity

/-! The Boolean searches here are reduced by Lean's kernel. -/
@[expose] public section
namespace MF25
open Screen

set_option maxRecDepth 48000
set_option maxHeartbeats 50000000

theorem four_upper : d 4 ≤ 12 := Nat.le_of_lt_succ (bound (R:=13) (by decide +kernel))
theorem five_upper : d 5 ≤ 20 := Nat.le_of_lt_succ (bound (R:=21) (by decide +kernel))
theorem six_upper : d 6 ≤ 32 := Nat.le_of_lt_succ (bound (R:=33) (by decide +kernel))
theorem seven_screen : possible 7 45 = false := by decide +kernel
theorem seven_upper : d 7 ≤ 44 := Nat.le_of_lt_succ (bound seven_screen)
theorem eight_screen : possible 8 59 = false := by decide +kernel
theorem eight_upper : d 8 ≤ 58 := Nat.le_of_lt_succ (bound eight_screen)

theorem seven_equation {r : ℕ} (h : 45 ≤ r) : Obstruction 7 r := by
  by_contra no
  have := Screen.necessary no h
  simp [seven_screen] at this

#print axioms MF25.seven_upper
#print axioms MF25.seven_equation
#print axioms MF25.eight_upper
end MF25
