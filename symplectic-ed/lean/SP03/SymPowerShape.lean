module
public import SP03.SymPowerIndex
public import SP03.SymPowerChart

/-! Verification of the common chart and the two distinguished monomials. -/
@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false
theorem frame : Form chart index where
  columns := by decide +kernel
  groups := by decide +kernel
  shifts := by decide +kernel
  triples := by decide +kernel
  one := by decide +kernel
  two := by decide +kernel

#print axioms frame
end SP03.SymPower.Constants
end
