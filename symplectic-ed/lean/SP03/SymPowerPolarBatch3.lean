module
public import SP03.SymPowerPolarBatch2
public import SP03.SymPowerIndex
public import SP03.SymPowerChart
public import SP03.SymPowerMoves

@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem polarBatch3_3200 : between 3120 3200 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch3_3280 : between 3200 3280 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch3_3360 : between 3280 3360 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch3_3440 : between 3360 3440 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch3_3520 : between 3440 3520 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch3_3600 : between 3520 3600 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch3_3680 : between 3600 3680 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch3_3760 : between 3680 3760 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch3_3840 : between 3760 3840 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch3_3920 : between 3840 3920 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch3_4000 : between 3920 4000 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch3_4080 : between 4000 4080 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch3_4160 : between 4080 4160 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch3_ : between 3120 4160 (data1.quartic chart) :=
  (SymHidden.join polarBatch3_3200 (SymHidden.join polarBatch3_3280 (SymHidden.join polarBatch3_3360 (SymHidden.join polarBatch3_3440 (SymHidden.join polarBatch3_3520 (SymHidden.join polarBatch3_3600 (SymHidden.join polarBatch3_3680 (SymHidden.join polarBatch3_3760 (SymHidden.join polarBatch3_3840 (SymHidden.join polarBatch3_3920 (SymHidden.join polarBatch3_4000 (SymHidden.join polarBatch3_4080 polarBatch3_4160))))))))))))

end SP03.SymPower.Constants
end
