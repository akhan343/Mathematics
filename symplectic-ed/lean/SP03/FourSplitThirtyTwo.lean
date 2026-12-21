module
public import SP03.FourSplitHalves

/-! Length and comparison with the generic count in a single joint character. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

open Module Series.Gauge.Plane.Pole SP03.Odd.Recursion

theorem length_thirty_two (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    finrank ℂ (A d) = 6976 + 32 * finrank ℂ (mirrorMinus d) := by
  rw [diagonal_length v f,mirror_dim v f,← mul_assoc]
  norm_num

theorem correction_thirty_two (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    {w : Weights 3} (i : AlgebraicIndependent ℚ w) :
    remainder w = 2400 + 16 * finrank ℂ (mirrorMinus d) + loss d / 2 ∧ 2 ∣ loss d := by
  rw [show 16 = 8 * 2 by decide, mul_assoc,← mirror_dim v f]
  exact correction v f i

theorem test_thirty_two (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U)) (c : Series.Flags.Choices U) :
    Merge.Integral c ↔ 32 * finrank ℂ (mirrorMinus d) + loss d = 24416 := by
  rw [test_with_loss v f a c,mirror_dim v f,← mul_assoc]
  norm_num

theorem test_763 (v : AlgebraicIndependent ℚ d) (e : EdIntegral (diagonal d))
    {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U)) (c : Series.Flags.Choices U) :
    Merge.Integral c ↔ finrank ℂ (mirrorMinus d) = 763 := by
  rw [test_integral v e a c,mirror_dim v (sample_finite (Series.JointBridge.diagonal_sample v) e)]
  omega

end SP03.Triple.FourSplit
end
