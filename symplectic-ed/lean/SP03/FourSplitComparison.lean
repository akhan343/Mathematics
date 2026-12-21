module
public import SP03.FourSplitLength
public import SP03.JointBridgePole
public import SP03.PackComparison

/-! Separate the diagonal sector from the exact loss on specialization. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

open Module Series.Gauge.Plane.Pole SP03.Odd.Recursion

theorem sector_bound (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    {w : Weights 3} (i : AlgebraicIndependent ℚ w) :
    2400 + 4 * finrank ℂ (sector d) ≤ remainder w := by
  have h := length_le_degree f
  have g := SP03.Odd.Recursion.degree i
  rw [Triangle.ed_three,show 3+1=4 by decide] at g
  rw [g,length_formula v f] at h
  omega

theorem degree_of_integral (v : AlgebraicIndependent ℚ d) (e : EdIntegral (diagonal d)) :
    edDegree 4 = 6976 + 8 * finrank ℂ (sector d) := by
  have f := sample_finite (Series.JointBridge.diagonal_sample v) e
  exact (finite_specialization f e).symm.trans (length_formula v f)

theorem odd_of_integral (v : AlgebraicIndependent ℚ d) (e : EdIntegral (diagonal d))
    {w : Weights 3} (i : AlgebraicIndependent ℚ w) :
    remainder w = 2400 + 4 * finrank ℂ (sector d) := by
  have g := SP03.Odd.Recursion.degree i
  rw [Triangle.ed_three,show 3+1=4 by decide,degree_of_integral v e] at g
  omega

theorem sector_test (v : AlgebraicIndependent ℚ d) (e : EdIntegral (diagonal d))
    {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U)) (c : Series.Flags.Choices U) :
    Merge.Integral c ↔ finrank ℂ (sector d) = 3052 := by
  rw [Merge.Pack.integral_iff_degree a c,generic_iff_degree,degree_of_integral v e]
  omega

end SP03.Triple.FourSplit
end
