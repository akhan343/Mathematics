module
public import SP03.SymPowerPolarBatch0
public import SP03.SymPowerIndex
public import SP03.SymPowerChart
public import SP03.SymPowerMoves

@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem polarBatch1_1120 : between 1040 1120 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch1_1200 : between 1120 1200 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch1_1280 : between 1200 1280 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch1_1360 : between 1280 1360 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch1_1440 : between 1360 1440 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch1_1520 : between 1440 1520 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch1_1600 : between 1520 1600 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch1_1680 : between 1600 1680 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch1_1760 : between 1680 1760 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch1_1840 : between 1760 1840 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch1_1920 : between 1840 1920 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch1_2000 : between 1920 2000 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch1_2080 : between 2000 2080 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch1_ : between 1040 2080 (data1.quartic chart) :=
  (SymHidden.join polarBatch1_1120 (SymHidden.join polarBatch1_1200 (SymHidden.join polarBatch1_1280 (SymHidden.join polarBatch1_1360 (SymHidden.join polarBatch1_1440 (SymHidden.join polarBatch1_1520 (SymHidden.join polarBatch1_1600 (SymHidden.join polarBatch1_1680 (SymHidden.join polarBatch1_1760 (SymHidden.join polarBatch1_1840 (SymHidden.join polarBatch1_1920 (SymHidden.join polarBatch1_2000 polarBatch1_2080))))))))))))

end SP03.SymPower.Constants
end
