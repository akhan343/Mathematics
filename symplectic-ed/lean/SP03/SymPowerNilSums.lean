module
public import SP03.SymPowerNilCoeffs
public import SP03.SymPowerIndex
public import SP03.SymPowerChart
public import SP03.SymPowerMoves

@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem nilSum_20 : between 0 20 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_40 : between 20 40 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_60 : between 40 60 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_80 : between 60 80 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_100 : between 80 100 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_120 : between 100 120 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_140 : between 120 140 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_160 : between 140 160 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_180 : between 160 180 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_200 : between 180 200 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_220 : between 200 220 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_240 : between 220 240 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_260 : between 240 260 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_280 : between 260 280 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_300 : between 280 300 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_320 : between 300 320 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_340 : between 320 340 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_360 : between 340 360 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_380 : between 360 380 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_400 : between 380 400 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_420 : between 400 420 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_430 : between 420 430 (Shift.finish maps data0 chart) :=
  segment (by decide +kernel)

theorem nilSum_ : between 0 430 (Shift.finish maps data0 chart) :=
  (SymHidden.join nilSum_20 (SymHidden.join nilSum_40 (SymHidden.join nilSum_60 (SymHidden.join nilSum_80 (SymHidden.join nilSum_100 (SymHidden.join nilSum_120 (SymHidden.join nilSum_140 (SymHidden.join nilSum_160 (SymHidden.join nilSum_180 (SymHidden.join nilSum_200 (SymHidden.join nilSum_220 (SymHidden.join nilSum_240 (SymHidden.join nilSum_260 (SymHidden.join nilSum_280 (SymHidden.join nilSum_300 (SymHidden.join nilSum_320 (SymHidden.join nilSum_340 (SymHidden.join nilSum_360 (SymHidden.join nilSum_380 (SymHidden.join nilSum_400 (SymHidden.join nilSum_420 nilSum_430)))))))))))))))))))))

end SP03.SymPower.Constants
end
