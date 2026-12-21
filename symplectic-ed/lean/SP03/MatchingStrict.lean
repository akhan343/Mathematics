module
public import SP03.MatchingTail

/-! The contribution of exactly one crossing pair gives a simple positive
lower bound on the gain over supermultiplicativity. -/
@[expose] public section
noncomputable section
namespace SP03.Matching
open Matrix
variable {m n : ℕ}

theorem lower_pos (m : ℕ) : 0<lower m := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m _ h =>
    rw [lower]
    positivity

theorem one_crossing (m n : ℕ) :
    8*(m+1)*(n+1)*lower m*lower n ≤ crossing n (m+1) := by
  induction m using Nat.twoStepInduction with
  | zero => rw [crossing,lower]; exact le_of_eq (by ring)
  | one =>
    rw [crossing,crossing,crossing,lower.eq_2,zero_add n]
    have l : lower 1*lower n ≤ lower (n+1) := by
      cases n with
      | zero => decide
      | succ n =>
        change 4*lower (n+1) ≤ lower (n+2)
        rw [lower]
        exact Nat.le_add_right _ _
    rw [lower] at l
    nlinarith [Nat.mul_le_mul_left (8*(n+1)) l]
  | more m u v =>
    have w : lower (m+2)*lower n ≤ lower (m+2+n) := by
      cases n with
      | zero => simp [lower]
      | succ n => rw [← crossing_eq (m+2) n]; exact Nat.le_add_left _ _
    rw [crossing,show m+1+n+1=m+2+n by omega]
    have l := Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left 4 v) (Nat.mul_le_mul_left (m+2) (Nat.mul_le_mul_left 8 u)))
      (Nat.mul_le_mul_left (n+1) (Nat.mul_le_mul_left 8 w))
    apply le_trans _ l
    rw [lower]
    exact le_of_eq (by ring)

theorem strict_bound (m n : ℕ) :
    edDegree (m+1)*edDegree (n+1)+8*(m+1)*(n+1)*lower m*lower n ≤
    edDegree (m+1+(n+1)) :=
  (Nat.add_le_add_left (one_crossing m n) _).trans (plus_crossing _ _)

theorem strict (h : 0<m) (g : 0<n) :
    edDegree m * edDegree n < edDegree (m+n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero g.ne'
  apply lt_of_lt_of_le _ (strict_bound m n)
  have u := lower_pos m
  have v := lower_pos n
  exact Nat.lt_add_of_pos_right (by positivity)

theorem rank_four_step : 4 * edDegree 3 + 576 ≤ edDegree 4 := singleton_gain 2

theorem rank_four_generic {d : ℕ} (h : GenericCount 4 d) :
    1216 ≤ d ∧ 4*edDegree 3+576 ≤ d := by
  rw [← generic_iff_degree.mp h]
  exact ⟨rank_four,rank_four_step⟩

end SP03.Matching
