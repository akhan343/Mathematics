import SP03.SymAffineHighFactors
import SP03.SymAffineHighWeights
import SP03.SymAffineNextPencilValid

/-! Negative controls for the affine rank certificate. This script is
outside the theorem's imports. Each test checks both the original row
and the response to a specific change. -/
namespace SP03.SymAffine
open SymHidden (row)
set_option maxRecDepth 70000
set_option maxHeartbeats 90000000
set_option Elab.async false

private def changeBit (v : Array ℕ) (i : ℕ) :=
  v.setIfInBounds i (row v i ^^^ 1)

namespace High.Quintic.Data

-- Corrupt the retained coefficients at the last gap in the ordered list.
example : testSolve R L T 1298 = true := by decide +kernel
example : testSolve R L (changeBit T 1298) 1298 = false := by decide +kernel

end High.Quintic.Data

namespace Next.P6.Tables

-- Try each side of the switch from the second to the third multiplier.
example : difference y z t c 893 = true := by decide +kernel
example : difference y z t (changeBit c 893) 893 = false := by decide +kernel
example : difference y z t c 894 = true := by decide +kernel
example : difference y z t (changeBit c 894) 894 = false := by decide +kernel

-- The final pivot takes its output from row 1496 - 148 of x.
example : P6.inverse a c x w 1496 = true := by decide +kernel
example : P6.inverse a c (changeBit x 1348) w 1496 = false := by decide +kernel

end Next.P6.Tables

namespace High.Sextic.Data
open Next.Beta (J)
open Quintic.Data (D)

-- Check a direct relation and the final relation of the second stage.
example : test D J W Q 0 = true := by decide +kernel
example : test D (changeBit J 0) W Q 0 = false := by decide +kernel
example : test D J W Q 802 = true := by decide +kernel
example : test D J W #[] 802 = false := by decide +kernel

end High.Sextic.Data
end SP03.SymAffine
