module
public import SP03.SymPowerPolarBatch6
public import SP03.SymPowerIndex
public import SP03.SymPowerChart
public import SP03.SymPowerMoves

@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem polarTests : Checked chart index true data1 maps where
  coeff := polarCoeff_
  extra := polarExtra
  W := polarWeight_
  H := polarEdge_
  reductions := (SymHidden.join polarBatch0_ (SymHidden.join polarBatch1_ (SymHidden.join polarBatch2_ (SymHidden.join polarBatch3_ (SymHidden.join polarBatch4_ (SymHidden.join polarBatch5_ polarBatch6_))))))
  sums := polarSum_

#print axioms polarTests

end SP03.SymPower.Constants
end
