module
public import SP03.SymPowerPolarBatch5
public import SP03.SymPowerIndex
public import SP03.SymPowerChart
public import SP03.SymPowerMoves

@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem polarBatch6_6320 : between 6240 6320 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch6_6400 : between 6320 6400 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch6_6480 : between 6400 6480 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch6_6560 : between 6480 6560 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch6_6640 : between 6560 6640 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch6_6720 : between 6640 6720 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch6_6800 : between 6720 6800 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch6_6880 : between 6800 6880 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch6_6960 : between 6880 6960 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch6_7040 : between 6960 7040 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch6_7120 : between 7040 7120 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch6_7200 : between 7120 7200 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch6_7280 : between 7200 7280 (data1.quartic chart) :=
  segment (by decide +kernel)

theorem polarBatch6_ : between 6240 7280 (data1.quartic chart) :=
  (SymHidden.join polarBatch6_6320 (SymHidden.join polarBatch6_6400 (SymHidden.join polarBatch6_6480 (SymHidden.join polarBatch6_6560 (SymHidden.join polarBatch6_6640 (SymHidden.join polarBatch6_6720 (SymHidden.join polarBatch6_6800 (SymHidden.join polarBatch6_6880 (SymHidden.join polarBatch6_6960 (SymHidden.join polarBatch6_7040 (SymHidden.join polarBatch6_7120 (SymHidden.join polarBatch6_7200 polarBatch6_7280))))))))))))

end SP03.SymPower.Constants
end
