module
public import SP03.SymPowerPolarBatch1
public import SP03.SymPowerIndex
public import SP03.SymPowerChart
public import SP03.SymPowerMoves

@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem polarBatch2_2160 : between 2080 2160 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch2_2240 : between 2160 2240 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch2_2320 : between 2240 2320 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch2_2400 : between 2320 2400 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch2_2480 : between 2400 2480 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch2_2560 : between 2480 2560 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch2_2640 : between 2560 2640 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch2_2720 : between 2640 2720 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch2_2800 : between 2720 2800 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch2_2880 : between 2800 2880 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch2_2960 : between 2880 2960 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch2_3040 : between 2960 3040 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch2_3120 : between 3040 3120 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch2_ : between 2080 3120 (data1.quartic chart) :=
  (SymHidden.join polarBatch2_2160 (SymHidden.join polarBatch2_2240 (SymHidden.join polarBatch2_2320 (SymHidden.join polarBatch2_2400 (SymHidden.join polarBatch2_2480 (SymHidden.join polarBatch2_2560 (SymHidden.join polarBatch2_2640 (SymHidden.join polarBatch2_2720 (SymHidden.join polarBatch2_2800 (SymHidden.join polarBatch2_2880 (SymHidden.join polarBatch2_2960 (SymHidden.join polarBatch2_3040 polarBatch2_3120))))))))))))

end SP03.SymPower.Constants
end
