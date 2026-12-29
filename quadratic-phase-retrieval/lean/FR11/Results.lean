module
public import FR11.FanExact
public import FR11.Seven
public import FR11.HopfPositive
public import FR11.Quintic
public import FR11.Four
public import FR11.GeneralSmall
public import FR11.GeneralThree
public import FR11.GeneralPauli

/-! # Unrestricted counts proved here -/

@[expose] public section
noncomputable section
namespace FR11

theorem minimum_mono (𝕜 : Type*) [RCLike 𝕜] : Monotone (minimum 𝕜) :=
  monotone_nat_of_le_succ (fun _ => minimum_step)

theorem real_initial :
    minimum ℝ 1 = 1 ∧ minimum ℝ 2 = 2 ∧ minimum ℝ 3 = 5 ∧
    minimum ℝ 4 = 6 ∧ minimum ℝ 5 = 9 ∧ minimum ℝ 6 = 10 ∧
    minimum ℝ 9 = 17 ∧ minimum ℝ 10 = 18 :=
  ⟨real_one, real_two, real_three, Fan.exact_power_extra 0, Fan.exact_five,
    Fan.exact_six, Fan.exact_power 2, Fan.exact_power_extra 2⟩

theorem complex_initial :
    minimum ℂ 1 = 1 ∧ minimum ℂ 2 = 3 ∧ minimum ℂ 3 = 8 ∧ minimum ℂ 4 = 10 :=
  ⟨complex_one, Pauli.complex_two, Three.complex_three, complex_four⟩

theorem real_improved (n : ℕ) (hn : 2 ≤ n) :
    minimum ℝ (4*n-1) ≤ minimum ℝ (4*n) ∧ minimum ℝ (4*n) ≤ 8*n-4 :=
  ⟨minimum_mono ℝ (Nat.sub_le _ _), Hopf.Generic.upper n hn⟩

theorem real_seven_eight :
    10 ≤ minimum ℝ 7 ∧ minimum ℝ 7 ≤ minimum ℝ 8 ∧ minimum ℝ 8 ≤ 12 :=
  ⟨Fan.seven_lower, minimum_step, minimum_le Eight.feasible⟩

theorem real_eleven_twelve :
    18 ≤ minimum ℝ 11 ∧ minimum ℝ 11 ≤ minimum ℝ 12 ∧ minimum ℝ 12 ≤ 20 :=
  ⟨Fan.lower_power_extra 2 (by decide), real_improved 3 (by decide)⟩

#print axioms minimum_mono
#print axioms real_initial
#print axioms complex_initial
#print axioms real_improved
#print axioms real_seven_eight
#print axioms real_eleven_twelve

end FR11
