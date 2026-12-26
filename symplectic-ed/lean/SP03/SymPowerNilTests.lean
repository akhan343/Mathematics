module
public import SP03.SymPowerNilBatch6
public import SP03.SymPowerIndex
public import SP03.SymPowerChart
public import SP03.SymPowerMoves

@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem nilTests : Checked chart index false data0 maps where
  coeff := nilCoeff_
  extra := nilExtra
  W := nilWeight_
  H := nilEdge_
  reductions := (SymHidden.join nilBatch0_ (SymHidden.join nilBatch1_ (SymHidden.join nilBatch2_ (SymHidden.join nilBatch3_ (SymHidden.join nilBatch4_ (SymHidden.join nilBatch5_ nilBatch6_))))))
  sums := nilSum_

#print axioms nilTests

end SP03.SymPower.Constants
end
