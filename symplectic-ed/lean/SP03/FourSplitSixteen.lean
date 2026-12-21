module
public import SP03.FourSplitParity

/-! Sixteenfold length reduction, with an explicit correction for possible escape. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

open Module Series.Gauge.Plane.Pole SP03.Odd.Recursion

def loss (d : I₄ → ℂ) := edDegree 4 - finrank ℂ (A d)

theorem diagonal_length (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    finrank ℂ (A d) = 6976 + 16 * finrank ℂ (minus d) := by
  rw [length_formula v f,parity_dim v f,← mul_assoc]
  norm_num

theorem correction (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    {w : Weights 3} (i : AlgebraicIndependent ℚ w) :
    remainder w = 2400 + 8 * finrank ℂ (minus d) + loss d / 2 ∧ 2 ∣ loss d := by
  have h : finrank ℂ (A d) ≤ edDegree 4 := length_le_degree f
  have g := SP03.Odd.Recursion.degree i
  rw [Triangle.ed_three,show 3+1=4 by decide] at g
  have u := diagonal_length v f
  unfold loss
  omega

theorem degree_formula (v : AlgebraicIndependent ℚ d) (e : EdIntegral (diagonal d)) :
    edDegree 4 = 6976 + 16 * finrank ℂ (minus d) := by
  have f := sample_finite (Series.JointBridge.diagonal_sample v) e
  exact (finite_specialization f e).symm.trans (diagonal_length v f)

theorem test_with_loss (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U)) (c : Series.Flags.Choices U) :
    Merge.Integral c ↔ 16 * finrank ℂ (minus d) + loss d = 24416 := by
  rw [Merge.Pack.integral_iff_degree a c,generic_iff_degree]
  have h : finrank ℂ (A d) ≤ edDegree 4 := length_le_degree f
  have u := diagonal_length v f
  unfold loss
  omega

theorem test_integral (v : AlgebraicIndependent ℚ d) (e : EdIntegral (diagonal d))
    {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U)) (c : Series.Flags.Choices U) :
    Merge.Integral c ↔ finrank ℂ (minus d) = 1526 := by
  rw [Merge.Pack.integral_iff_degree a c,generic_iff_degree,degree_formula v e]
  omega

end SP03.Triple.FourSplit
end
