module
public import SP03.SymPowerNilBatch4
public import SP03.SymPowerIndex
public import SP03.SymPowerChart
public import SP03.SymPowerMoves

@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem nilBatch5_5280 : between 5200 5280 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch5_5360 : between 5280 5360 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch5_5440 : between 5360 5440 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch5_5520 : between 5440 5520 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch5_5600 : between 5520 5600 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch5_5680 : between 5600 5680 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch5_5760 : between 5680 5760 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch5_5840 : between 5760 5840 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch5_5920 : between 5840 5920 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch5_6000 : between 5920 6000 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch5_6080 : between 6000 6080 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch5_6160 : between 6080 6160 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch5_6240 : between 6160 6240 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch5_ : between 5200 6240 (data0.quartic chart) :=
  (SymHidden.join nilBatch5_5280 (SymHidden.join nilBatch5_5360 (SymHidden.join nilBatch5_5440 (SymHidden.join nilBatch5_5520 (SymHidden.join nilBatch5_5600 (SymHidden.join nilBatch5_5680 (SymHidden.join nilBatch5_5760 (SymHidden.join nilBatch5_5840 (SymHidden.join nilBatch5_5920 (SymHidden.join nilBatch5_6000 (SymHidden.join nilBatch5_6080 (SymHidden.join nilBatch5_6160 nilBatch5_6240))))))))))))

end SP03.SymPower.Constants
end
