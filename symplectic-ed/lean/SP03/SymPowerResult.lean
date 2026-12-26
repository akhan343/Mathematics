module
public import SP03.SymPowerProjective
public import SP03.SymPowerNilTests
public import SP03.SymPowerPolarTests

/-! No nonzero projective point survives either trace test at the marked data. -/
@[expose] public section
noncomputable section
namespace SP03.SymPower
open SymHidden
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
open SymBoundary SymBoundary.Tail MvPolynomial
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps

open Constants

theorem ordinary : SymFlag.Powers false := all_powers nilTests
theorem mixed : SymFlag.Powers true := all_powers polarTests

theorem exclusion : Exclusion marked := projective nilTests polarTests

#print axioms ordinary
#print axioms mixed
#print axioms exclusion
end SP03.SymPower
end
