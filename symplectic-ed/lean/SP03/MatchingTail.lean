module
public import SP03.MatchingGrowth
public import SP03.GaugeTail

/-! A growing range of low limiting ranks accounts for less than any
fixed exponential fraction of the symplectic ED degree. -/
@[expose] public section
noncomputable section
namespace SP03.Matching
open Matrix
variable {m n : ℕ}

open Series Finset
variable {r b c : ℕ}

theorem power_cost (v : 1 ≤ m) (h : 6*r^2 ≤ m) :
    (weight m r)^2 ≤ 324^m * m^(6*r^2) := by
  have l : r ≤ m := by nlinarith
  have a : (8*m*r+1)^2 ≤ 81*m^3 := by
    calc
      _ ≤ (8*m*r+m)^2 := Nat.pow_le_pow_left (by omega) _
      _ = (8*r+1)^2*m^2 := by ring
      _ ≤ (81*m)*m^2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  have t : weight m r ≤ 2^m*(8*m*r+1)^(2*r^2) := by
    rw [weight_centre]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) (Gauge.growth l)
  calc
    _ ≤ (2^m*(8*m*r+1)^(2*r^2))^2 := Nat.pow_le_pow_left t _
    _ = 4^m*((8*m*r+1)^2)^(2*r^2) := by
      rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,
        Nat.mul_comm m,Nat.mul_comm (2*r^2),pow_mul (2:ℕ) 2]
      rfl
    _ ≤ 4^m*(81*m^3)^(2*r^2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _)
    _ = 4^m*81^(2*r^2)*m^(6*r^2) := by
      rw [mul_pow,← mul_assoc,← pow_mul,show 3*(2*r^2)=6*r^2 by ring]
    _ ≤ 4^m*81^m*m^(6*r^2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
    _ = _ := by rw [← mul_pow]; rfl

theorem budget (b m r : ℕ) (h : (6*b+1)*r^2 ≤ b*m) :
    6*r^2 ≤ m ∧ m ≤ (6*b+1)*(m-6*r^2) := by
  have a : 6*r^2 ≤ m := by
    by_contra! u
    have w := Nat.mul_le_mul_left b u.le
    nlinarith
  refine ⟨a,?_⟩
  rw [Nat.mul_sub]
  apply Nat.le_sub_of_add_le
  nlinarith

theorem one_weight (v : 1 ≤ m) (size : (324*c^2)^(6*b+1) ≤ m)
    (h : (6*b+1)*r^2 ≤ b*m) : c^m * weight m r ≤ edDegree m := by
  obtain ⟨a,d⟩ := budget b m r h
  refine (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ?_
  rw [mul_pow]
  calc
    _ ≤ (c^m)^2 * (324^m * m^(6*r^2)) := Nat.mul_le_mul_left _ (power_cost v a)
    _ = (324*c^2)^m * m^(6*r^2) := by
      rw [mul_pow 324,← pow_mul,← pow_mul,Nat.mul_comm m 2]
      ring
    _ ≤ m^(m-6*r^2) * m^(6*r^2) := by
      apply Nat.mul_le_mul_right
      by_cases w : c=0
      · simp [w,show m≠0 by omega]
      have l : 0<324*c^2 := by positivity
      apply (Nat.pow_le_pow_right l d).trans
      rw [pow_mul]
      exact Nat.pow_le_pow_left size _
    _ = m^m := by rw [← pow_add,Nat.sub_add_cancel a]
    _ ≤ (2*m)^m := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := superexponential m

def early (b m : ℕ) :=
  (Finset.range (m+1)).filter (fun r => (6*b+1)*r^2 ≤ b*m)

theorem growing_ranks (b c m : ℕ) (size : (324*(2*c)^2)^(6*b+1) ≤ m) (v : 1 ≤ m) :
    c^m * (∑ r ∈ early b m, weight m r) ≤ edDegree m := by
  have u : (early b m).card ≤ 2^m :=
    (card_filter_le _ _).trans (by rw [card_range]; exact Nat.lt_two_pow_self)
  have s : (2*c)^m * (∑ r ∈ early b m, weight m r) ≤ (early b m).card * edDegree m := by
    rw [Finset.mul_sum]
    simpa only [Finset.sum_const,smul_eq_mul] using
      (Finset.sum_le_sum (s:=early b m) (fun r hr => one_weight v size (mem_filter.mp hr).2))
  rw [mul_pow,mul_assoc] at s
  exact Nat.le_of_mul_le_mul_left (s.trans (Nat.mul_le_mul_right _ u)) (by positivity)

end SP03.Matching
