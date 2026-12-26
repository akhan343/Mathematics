module
public import SP03.SymPowerNilSums
public import SP03.SymPowerIndex
public import SP03.SymPowerChart
public import SP03.SymPowerMoves

@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem nilBatch0_80 : between 0 80 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch0_160 : between 80 160 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch0_240 : between 160 240 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch0_320 : between 240 320 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch0_400 : between 320 400 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch0_480 : between 400 480 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch0_560 : between 480 560 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch0_640 : between 560 640 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch0_720 : between 640 720 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch0_800 : between 720 800 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch0_880 : between 800 880 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch0_960 : between 880 960 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch0_1040 : between 960 1040 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch0_ : between 0 1040 (data0.quartic chart) :=
  (SymHidden.join nilBatch0_80 (SymHidden.join nilBatch0_160 (SymHidden.join nilBatch0_240 (SymHidden.join nilBatch0_320 (SymHidden.join nilBatch0_400 (SymHidden.join nilBatch0_480 (SymHidden.join nilBatch0_560 (SymHidden.join nilBatch0_640 (SymHidden.join nilBatch0_720 (SymHidden.join nilBatch0_800 (SymHidden.join nilBatch0_880 (SymHidden.join nilBatch0_960 nilBatch0_1040))))))))))))

end SP03.SymPower.Constants
end
