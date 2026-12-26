module
public import SP03.SymAffineHighBridge
public import SP03.SymAffineHighFiveBlock14
public import SP03.SymAffineHighAction1
public import SP03.SymAffineHighAction2
public import SP03.SymAffineHighAction3
public import SP03.SymAffineHighAction4
public import SP03.SymAffineHighAction5
public import SP03.SymAffineHighAction6
public import SP03.SymAffineHighCancelBlock32

/-! Assemble the ordinary commutations, all required multiplication
tables and the two stages of sextic cancellation. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.High
open SymRank Module
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

theorem verified : Certificates where
  folded := Quintic.Data.upto1444
  powers := by
    intro i lo hi
    interval_cases i
    · exact Quintic.Data.action1
    · exact Quintic.Data.action2
    · exact Quintic.Data.action3
    · exact Quintic.Data.action4
    · exact Quintic.Data.action5
    exact Quintic.Data.action6
  cancel := Sextic.Data.done803

theorem fifth : U₅ ≤ lowSpace := verified.fifth

theorem fifth_bound : finrank k U₅ ≤ 3423 := dim_bound fifth

#print axioms verified
#print axioms fifth
#print axioms fifth_bound
end SP03.SymAffine.High
end
