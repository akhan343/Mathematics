module
public import SP03.SymPowerFront
public import SP03.SymPowerShape
public import SP03.SymPowerPlan
public import SP03.SymPowerShiftTest
public import SP03.SymPowerTrace
public import SP03.SymFourthResult
public import SP03.SymFlagResult

/-! The two systems use the same monomial lists. Combine the trace row,
the power certificates and the cubic reductions over an arbitrary field. -/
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

theorem first_two {p : Bool} {d : Data} (c : Checked chart index p d maps) :
    SymFlag.Front p :=
  Checked.front frame c quarticPlan limits_ shifted (Trace.relation p)

theorem all_powers {p : Bool} {d : Data} (c : Checked chart index p d maps) :
    SymFlag.Powers p := by
  cases p
  · exact ⟨first_two c,SymFourth.quintic0 3 (by decide) (by decide),
      SymFourth.quintic0 4 (by decide) (by decide),SymFourth.pow0⟩
  · exact ⟨first_two c,SymFourth.quintic1 3 (by decide) (by decide),
      SymFourth.quintic1 4 (by decide) (by decide),SymFourth.pow1⟩

theorem projective {a b : Data} (nil : Checked chart index false a maps)
    (polar : Checked chart index true b maps) : Exclusion marked :=
  SymFlag.marked_exclusion (all_powers nil) (all_powers polar)

#print axioms projective
end SP03.SymPower
end
