module
public import SP03.SymAffineHighResult
public import SP03.SymAffineNextPencilResult

/-! The marked affine rank certificate. The three degree-five actions and
the filtered span supply all the inputs to the closing pencil. These
conclusions concern the residue algebra at the fixed marked datum. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.Next
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber Module
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

theorem leading : P6.Leading :=
  ⟨High.Beta.valid1,High.Beta.valid2,High.Beta.valid3⟩

theorem base : finrank SymRank.k (SymRank.U Marked.chart) ≤ 3423 :=
  High.fifth_bound

theorem sixth : Pencil.step g U₅ ≤ High.highSpace :=
  P6.sixth leading High.fifth

def inputs : SymRank.Inputs Marked.chart :=
  P6.inputs leading High.fifth

theorem rank : Place.RankAtMost (data SymRank.sample) 3652 :=
  SymRank.residue_bound base inputs

#print axioms base
#print axioms sixth
#print axioms inputs
#print axioms rank
end SP03.SymAffine.Next
end
