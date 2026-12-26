module
public import SP03.SymPowerPolarBatch3
public import SP03.SymPowerIndex
public import SP03.SymPowerChart
public import SP03.SymPowerMoves

@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem polarBatch4_4240 : between 4160 4240 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch4_4320 : between 4240 4320 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch4_4400 : between 4320 4400 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch4_4480 : between 4400 4480 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch4_4560 : between 4480 4560 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch4_4640 : between 4560 4640 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch4_4720 : between 4640 4720 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch4_4800 : between 4720 4800 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch4_4880 : between 4800 4880 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch4_4960 : between 4880 4960 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch4_5040 : between 4960 5040 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch4_5120 : between 5040 5120 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch4_5200 : between 5120 5200 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch4_ : between 4160 5200 (data1.quartic chart) :=
  (SymHidden.join polarBatch4_4240 (SymHidden.join polarBatch4_4320 (SymHidden.join polarBatch4_4400 (SymHidden.join polarBatch4_4480 (SymHidden.join polarBatch4_4560 (SymHidden.join polarBatch4_4640 (SymHidden.join polarBatch4_4720 (SymHidden.join polarBatch4_4800 (SymHidden.join polarBatch4_4880 (SymHidden.join polarBatch4_4960 (SymHidden.join polarBatch4_5040 (SymHidden.join polarBatch4_5120 polarBatch4_5200))))))))))))

end SP03.SymPower.Constants
end
