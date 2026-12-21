module
public import SP03.PlaneUnion
public import SP03.PlaneProofs
public import SP03.PlaneValidate
public import SP03.TripleSupply
public import SP03.SliceTail

/-! The entire predicted two-plane contribution is a lower bound on the generic count. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


theorem two : Supplies 2 12 :=
  provide data2 table2 (by rw [← diag2_eq]; exact checks2) valid2 separated2
theorem three : Supplies 3 80 :=
  provide data3 table3 (by rw [← diag3_eq]; exact checks3) valid3 separated3

theorem diagonal_list {m : ℕ} {d : Idx m → ℂ} (a : AlgebraicIndependent ℚ d) :
    ListOf (diagonal d) (predicted m)
      (fun X => (Size 2 X ∨ Size 3 X) ∨ Slice.Four.FourRows X) :=
  combined two three a

theorem lower (m : ℕ) : 12*m.choose 2+80*m.choose 3+128*m.choose 4 ≤ centreCount m 2 := by
  obtain ⟨d,a,_,_⟩ := independent_on_open (P:=fun _ : Idx m → ℂ => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  exact (diagonal_list a).degree

theorem polynomial (m : ℕ) :
    3*(predicted m:ℤ) = 2*m*((m:ℤ)-1)*(8*(m:ℤ)^2-20*m+17) := by
  by_cases h : 3 ≤ m
  case neg => interval_cases m <;> norm_num [predicted,Nat.choose]
  have v (r : ℕ) (hr : r ≤ m) :
      (m.choose (r+1) : ℤ) * (r + (1:ℤ)) = m.choose r * ((m:ℤ)-r) := by
    have e := congrArg (fun t : ℕ => (t:ℤ)) (Nat.choose_succ_right_eq m r)
    simpa [Nat.cast_sub hr] using e
  have h₁ := v 1 (by omega)
  have h₂ := v 2 (by omega)
  have h₃ := v 3 h
  norm_num at h₁ h₂ h₃
  unfold predicted
  push_cast
  linear_combination (18+(40+16*((m:ℤ)-3))*((m:ℤ)-2))*h₁ +
    (80+32*((m:ℤ)-3))*h₂+96*h₃

theorem quartic (m : ℕ) :
    2*m*((m:ℤ)-1)*(8*(m:ℤ)^2-20*m+17) ≤ 3*(centreCount m 2:ℤ) := by
  rw [← polynomial]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (lower m : predicted m ≤ centreCount m 2))
    (by norm_num)

theorem rank_three : 116 ≤ centreCount 3 2 := by simpa [Nat.choose] using lower 3
theorem rank_four : 520 ≤ centreCount 4 2 := by simpa [Nat.choose] using lower 4

theorem third_term : 448 ≤ centreCount 4 3 := by
  have t := centre_convolution 3 1 3
  norm_num [convolution,counts,Fin.sum_univ_succ,(end_counts 1).1,(end_counts 1).2] at t
  have a := degree_centre 3
  norm_num [Fin.sum_univ_succ,(end_counts 3).1,(end_counts 3).2] at a
  have b := Triple.rank_three
  omega

theorem discriminant : 7824 ≤ collisionCount 4 := by
  rw [collision_four]
  have := rank_four
  have := third_term
  omega

end SP03.Series.Gauge.Plane
end

