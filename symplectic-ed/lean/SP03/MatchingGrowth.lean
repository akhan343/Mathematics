module
public import SP03.MatchingSurplus
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! A superexponential lower bound, from the matching recursion alone. -/
@[expose] public section
noncomputable section
namespace SP03.Matching
open Matrix
variable {m n : ℕ}

theorem ratio_bound (h : 0<m) : (m+2)^m ≤ 9*m^m := by
  have v : 0<(m:ℝ) := by exact_mod_cast h
  have r : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_three,Real.exp_pos 1]
  have k : ((m:ℝ)+2)^m ≤ 9*(m:ℝ)^m := by
    have a : ((m:ℝ)+2)=(2/(m:ℝ)+1)*m := by field_simp; ring
    rw [a,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _).trans ?_
    rwa [← Real.exp_natCast_mul,mul_div_cancel₀ _ v.ne']
  exact_mod_cast k

theorem lower_sq (m : ℕ) : (2*m)^m ≤ lower m ^ 2 := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m h _ =>
    by_cases w : m<2
    · interval_cases m <;> decide
    have a : (2*(m+2))^m ≤ 9*lower m^2 := by
      rw [mul_pow] at h ⊢
      calc
        _ ≤ 2^m*(9*m^m) := Nat.mul_le_mul_left _ (ratio_bound (by omega))
        _ = 9*(2^m*m^m) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h
    have b : 9*(2*(m+2))^2 ≤ ((m+1)*8)^2 := by
      rw [show 9 = (3:ℕ)^2 by decide,← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    calc
      _ = (2*(m+2))^m * (2*(m+2))^2 := pow_add _ m 2
      _ ≤ 9*lower m^2 * (2*(m+2))^2 := Nat.mul_le_mul_right _ a
      _ = 9*(2*(m+2))^2 * lower m^2 := by ring
      _ ≤ ((m+1)*8)^2 * lower m^2 := Nat.mul_le_mul_right _ b
      _ = ((m+1)*(8*lower m))^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (by rw [lower]; exact Nat.le_add_left _ _) _

theorem superexponential (m : ℕ) : (2*m)^m ≤ edDegree m ^ 2 :=
  (lower_sq m).trans (Nat.pow_le_pow_left (degree_lower m) 2)

theorem dominates (b m : ℕ) (h : b^2 < 2*m) (v : 0<m) : b^m < edDegree m := by
  by_contra! w
  have u := (superexponential m).trans (Nat.pow_le_pow_left w 2)
  rw [← pow_mul,Nat.mul_comm m, pow_mul] at u
  exact h.not_ge ((Nat.pow_le_pow_iff_left v.ne').mp u)

end SP03.Matching
