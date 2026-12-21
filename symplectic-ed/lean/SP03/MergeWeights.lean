module
public import SP03.ConeTransform
public import SP03.PlaneDegree

/-! Eliminating the intermediary stratum numbers by binomial inversion. No hypothesis on topological invariants is used. -/
@[expose] public section
namespace SP03.Merge
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000


noncomputable section
open Series Finset

/-- Alternating binomial transform of the verified limiting ranks. -/
def raw (m k : ℕ) : ℤ :=
  ∑ i ∈ range k, (-2:ℤ)^(k-(i+1)) *
    (m-(i+1)).choose (k-(i+1)) * ((-1:ℤ)^i * centreCount m (i+1))

theorem cancel (b h : ℕ) :
    (∑ j ∈ range (h+1),
      obstruction (b-j) (h-j) * ((-2:ℤ)^j * (b.choose j : ℤ))) =
      if h=0 then 1 else 0 := by
  have f (j : ℕ) (e : j ∈ range (h+1)) :
      obstruction (b-j) (h-j) * ((-2:ℤ)^j * (b.choose j : ℤ)) =
        (2:ℤ)^h*b.choose h*((-1:ℤ)^j*h.choose j) := by
    have hj : j ≤ h := Nat.lt_succ_iff.mp (mem_range.mp e)
    have u := congrArg (fun x : ℕ => (x:ℤ)) (Nat.choose_mul (n:=b) hj)
    simp only [Nat.cast_mul] at u
    rw [obstruction,show (2:ℤ)^h=2^(h-j)*2^j by rw [← pow_add,Nat.sub_add_cancel hj],
        show (-2:ℤ)^j=(-1)^j*2^j by rw [← mul_pow]; norm_num]
    linear_combination -(2:ℤ)^(h-j)*(-1:ℤ)^j*2^j*u
  rw [sum_congr rfl f,← mul_sum,Int.alternating_sum_range_choose]
  by_cases a : h=0 <;> simp [a]

theorem raw_valid (m : ℕ) : coneData m (raw m) := by
  intro r lo hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  unfold cone raw
  simp only [mul_sum]
  have grid := sum_lower_triangle (k+1) (fun t j => (-1:ℤ)^(k+1-1) * (obstruction (m-t) (k+1-t) *
      ((-2:ℤ)^(t-j) * (m-j).choose (t-j) * ((-1:ℤ)^(j-1) * centreCount m j))))
  simp only [Nat.add_sub_cancel] at grid
  simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one]
  rw [grid]
  have inner (i : ℕ) (e : i ∈ range (k+1)) :
      (∑ j ∈ range (k+1-i), (-1:ℤ)^k * (obstruction (m-(i+1+j)) (k+1-(i+1+j)) *
       ((-2:ℤ)^(i+1+j-(i+1)) * (m-(i+1)).choose (i+1+j-(i+1)) *
        ((-1:ℤ)^i * centreCount m (i+1))))) =
       if i=k then (centreCount m (k+1) : ℤ) else 0 := by
    have t := mem_range.mp e
    rw [show k+1-i=k-i+1 by omega]
    simp only [Nat.add_sub_cancel_left,← Nat.sub_sub m (i+1), ← Nat.sub_sub (k+1) (i+1),
      Nat.add_sub_add_right]
    rw [← mul_sum]
    simp only [← mul_assoc (obstruction _ _) (_ * _),← sum_mul]
    rw [cancel]
    by_cases v : i=k
    · subst i
      simp [← mul_assoc, ← mul_pow]
    · simp [v,show k-i≠0 by omega]
  rw [sum_congr rfl inner]
  simp

end
end SP03.Merge
