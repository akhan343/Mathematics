module
public import SP03.FourSplitCount
public import SP03.OddList
public import TauCeti.LinearAlgebra.Trace.Idempotent

/-! Character values on the affine algebra via the lengths of the fixed subschemes. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

open Module
theorem invol_trace {U : ComplexMat m} (u : SP03.Odd.Signs U)
    [Finite (Roots U)] [Module.Finite ℂ (AlgebraAt U)]
    (h : ∀ i : u.Fix, Simple U i.val.val) :
    LinearMap.trace ℂ (AlgebraAt U) u.flip.toLinearMap = (Nat.card u.Fix : ℂ) := by
  have sq : (u.flip.toLinearMap : Module.End ℂ (AlgebraAt U)) ^ 2 = 1 := by
    rw [pow_two]
    exact LinearMap.ext u.invol
  have t := TauCeti.LinearMap.two_mul_finrank_ker_one_add_of_sq_eq_one sq
  have b : LinearMap.ker (1 + u.flip.toLinearMap) = u.odd := by
    rw [add_comm]
    rfl
  rw [b,u.length h] at t
  push_cast at t
  linear_combination t

end SP03.Triple.FourSplit
end
