module
public import SP03.SymPowerNilBatch5
public import SP03.SymPowerIndex
public import SP03.SymPowerChart
public import SP03.SymPowerMoves

@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem nilBatch6_6320 : between 6240 6320 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch6_6400 : between 6320 6400 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch6_6480 : between 6400 6480 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch6_6560 : between 6480 6560 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch6_6640 : between 6560 6640 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch6_6720 : between 6640 6720 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch6_6800 : between 6720 6800 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch6_6880 : between 6800 6880 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch6_6960 : between 6880 6960 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch6_7040 : between 6960 7040 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch6_7120 : between 7040 7120 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch6_7200 : between 7120 7200 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch6_7280 : between 7200 7280 (data0.quartic chart) :=
  segment (by decide +kernel)

theorem nilBatch6_ : between 6240 7280 (data0.quartic chart) :=
  (SymHidden.join nilBatch6_6320 (SymHidden.join nilBatch6_6400 (SymHidden.join nilBatch6_6480 (SymHidden.join nilBatch6_6560 (SymHidden.join nilBatch6_6640 (SymHidden.join nilBatch6_6720 (SymHidden.join nilBatch6_6800 (SymHidden.join nilBatch6_6880 (SymHidden.join nilBatch6_6960 (SymHidden.join nilBatch6_7040 (SymHidden.join nilBatch6_7120 (SymHidden.join nilBatch6_7200 nilBatch6_7280))))))))))))

end SP03.SymPower.Constants
end
