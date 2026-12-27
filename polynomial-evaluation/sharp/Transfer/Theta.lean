module
public import Transfer.JacBridge
public import Transfer.LowerDeficit
public import Mathlib.Analysis.Asymptotics.Theta

/-! Deficit in the span model, with real subtraction and natural logarithms.
The inputs are the Xu–Wang limit and construction transported to MF25. -/
@[expose] public section
namespace MF25
open Filter Asymptotics Topology

theorem deficit_equivalent :
    (fun m : ℕ => (m:ℝ)^2 - (d m:ℝ)) ~[atTop]
      (fun m : ℕ => Real.log 2 * ((m:ℝ)^2 / Real.log (m:ℝ))) := by
  have h : (fun m : ℕ => (m:ℝ)^2 / Real.logb 2 (m:ℝ)) =
      (fun m : ℕ => Real.log 2 * ((m:ℝ)^2 / Real.log (m:ℝ))) := by
    funext m
    rw [Real.logb,div_div_eq_mul_div,mul_div_assoc',mul_comm]
  exact h ▸ sharp_equivalent

theorem deficit_theta :
    (fun m : ℕ => (m:ℝ)^2 - (d m:ℝ)) =Θ[atTop]
      (fun m : ℕ => (m:ℝ)^2 / Real.log (m:ℝ)) :=
  (isTheta_const_mul_right (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne').mp
    deficit_equivalent.isTheta

/-- A concrete version with constants and an explicit normalization. -/
theorem deficit_sandwich :
    ∀ᶠ m : ℕ in atTop,
      (1/2:ℝ) * (m:ℝ)^2 / Real.logb 2 (m:ℝ) < (m:ℝ)^2 - d m ∧
      (m:ℝ)^2 - d m ≤ (m:ℝ)^2 / Real.logb 2 (m:ℝ) := by
  filter_upwards [sharp_obstruction (show (1/2:ℝ) < 1 by norm_num),deficit_le_log]
    with m upper lower
  refine ⟨?_,lower⟩
  by_contra! h
  exact (upper (d m) (by linarith only [h])).blocks (maximum m).1

/-- Corresponding theorem for natural subtraction before coercion. -/
theorem deficit_nat_theta :
    (fun m : ℕ => ((m^2 - d m : ℕ) : ℝ)) =Θ[atTop]
      (fun m : ℕ => (m:ℝ)^2 / Real.log (m:ℝ)) := by
  have h : (fun m : ℕ => ((m^2 - d m : ℕ) : ℝ)) =ᶠ[atTop]
      (fun m : ℕ => (m:ℝ)^2 - d m) := by
    filter_upwards [eventually_ge_atTop 10] with m hm
    have le : d m ≤ m ^ 2 :=
      (upper_ten hm).le.trans (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    simp only [Nat.cast_sub le,Nat.cast_pow]
  exact h.isTheta.trans deficit_theta

#print axioms MF25.deficit_equivalent
#print axioms MF25.deficit_theta
#print axioms MF25.deficit_sandwich
#print axioms MF25.deficit_nat_theta
end MF25
