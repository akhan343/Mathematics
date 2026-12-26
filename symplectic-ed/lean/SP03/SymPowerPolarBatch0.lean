module
public import SP03.SymPowerPolarSums
public import SP03.SymPowerIndex
public import SP03.SymPowerChart
public import SP03.SymPowerMoves

@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem polarBatch0_80 : between 0 80 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch0_160 : between 80 160 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch0_240 : between 160 240 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch0_320 : between 240 320 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch0_400 : between 320 400 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch0_480 : between 400 480 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch0_560 : between 480 560 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch0_640 : between 560 640 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch0_720 : between 640 720 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch0_800 : between 720 800 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch0_880 : between 800 880 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch0_960 : between 880 960 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch0_1040 : between 960 1040 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch0_ : between 0 1040 (data1.quartic chart) :=
  (SymHidden.join polarBatch0_80 (SymHidden.join polarBatch0_160 (SymHidden.join polarBatch0_240 (SymHidden.join polarBatch0_320 (SymHidden.join polarBatch0_400 (SymHidden.join polarBatch0_480 (SymHidden.join polarBatch0_560 (SymHidden.join polarBatch0_640 (SymHidden.join polarBatch0_720 (SymHidden.join polarBatch0_800 (SymHidden.join polarBatch0_880 (SymHidden.join polarBatch0_960 polarBatch0_1040))))))))))))

end SP03.SymPower.Constants
end
