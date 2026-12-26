module
public import SP03.SymPowerPolarCoeffs
public import SP03.SymPowerIndex
public import SP03.SymPowerChart
public import SP03.SymPowerMoves

@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem polarSum_20 : between 0 20 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_40 : between 20 40 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_60 : between 40 60 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_80 : between 60 80 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_100 : between 80 100 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_120 : between 100 120 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_140 : between 120 140 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_160 : between 140 160 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_180 : between 160 180 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_200 : between 180 200 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_220 : between 200 220 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_240 : between 220 240 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_260 : between 240 260 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_280 : between 260 280 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_300 : between 280 300 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_320 : between 300 320 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_340 : between 320 340 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_360 : between 340 360 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_380 : between 360 380 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_400 : between 380 400 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_420 : between 400 420 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_430 : between 420 430 (Shift.finish maps data1 chart) :=
  segment (by decide +kernel)

theorem polarSum_ : between 0 430 (Shift.finish maps data1 chart) :=
  (SymHidden.join polarSum_20 (SymHidden.join polarSum_40 (SymHidden.join polarSum_60 (SymHidden.join polarSum_80 (SymHidden.join polarSum_100 (SymHidden.join polarSum_120 (SymHidden.join polarSum_140 (SymHidden.join polarSum_160 (SymHidden.join polarSum_180 (SymHidden.join polarSum_200 (SymHidden.join polarSum_220 (SymHidden.join polarSum_240 (SymHidden.join polarSum_260 (SymHidden.join polarSum_280 (SymHidden.join polarSum_300 (SymHidden.join polarSum_320 (SymHidden.join polarSum_340 (SymHidden.join polarSum_360 (SymHidden.join polarSum_380 (SymHidden.join polarSum_400 (SymHidden.join polarSum_420 polarSum_430)))))))))))))))))))))

end SP03.SymPower.Constants
end
