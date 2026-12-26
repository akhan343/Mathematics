module
public import SP03.SymPowerPolarBatch4
public import SP03.SymPowerIndex
public import SP03.SymPowerChart
public import SP03.SymPowerMoves

@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem polarBatch5_5280 : between 5200 5280 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch5_5360 : between 5280 5360 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch5_5440 : between 5360 5440 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch5_5520 : between 5440 5520 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch5_5600 : between 5520 5600 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch5_5680 : between 5600 5680 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch5_5760 : between 5680 5760 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch5_5840 : between 5760 5840 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch5_5920 : between 5840 5920 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch5_6000 : between 5920 6000 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch5_6080 : between 6000 6080 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch5_6160 : between 6080 6160 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch5_6240 : between 6160 6240 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch5_ : between 5200 6240 (data1.quartic chart) :=
  (SymHidden.join polarBatch5_5280 (SymHidden.join polarBatch5_5360 (SymHidden.join polarBatch5_5440 (SymHidden.join polarBatch5_5520 (SymHidden.join polarBatch5_5600 (SymHidden.join polarBatch5_5680 (SymHidden.join polarBatch5_5760 (SymHidden.join polarBatch5_5840 (SymHidden.join polarBatch5_5920 (SymHidden.join polarBatch5_6000 (SymHidden.join polarBatch5_6080 (SymHidden.join polarBatch5_6160 polarBatch5_6240))))))))))))

end SP03.SymPower.Constants
end
