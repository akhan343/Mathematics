module
public import SP03.SymPowerMoves
public import SP03.SymPowerChart

/-! The common multipliers and order of the coordinates for the final sums. -/
@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem shifted : Shift.Sound maps chart where
  fits := by decide +kernel
  clears := by decide +kernel
  headX := by decide +kernel
  headY := by decide +kernel

#print axioms shifted
end SP03.SymPower.Constants
end
