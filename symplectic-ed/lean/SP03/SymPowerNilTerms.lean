module
public import SP03.SymPowerNilData
public import SP03.SymPowerIndex
public import SP03.SymPowerChart
public import SP03.SymPowerMoves

@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem nilWeight_60 : between 0 60 (data0.validW chart) :=
  segment (by decide +kernel)

theorem nilWeight_120 : between 60 120 (data0.validW chart) :=
  segment (by decide +kernel)

theorem nilWeight_180 : between 120 180 (data0.validW chart) :=
  segment (by decide +kernel)

theorem nilWeight_240 : between 180 240 (data0.validW chart) :=
  segment (by decide +kernel)

theorem nilWeight_300 : between 240 300 (data0.validW chart) :=
  segment (by decide +kernel)

theorem nilWeight_360 : between 300 360 (data0.validW chart) :=
  segment (by decide +kernel)

theorem nilWeight_420 : between 360 420 (data0.validW chart) :=
  segment (by decide +kernel)

theorem nilWeight_480 : between 420 480 (data0.validW chart) :=
  segment (by decide +kernel)

theorem nilWeight_528 : between 480 528 (data0.validW chart) :=
  segment (by decide +kernel)

theorem nilWeight_ : between 0 528 (data0.validW chart) :=
  (SymHidden.join nilWeight_60 (SymHidden.join nilWeight_120 (SymHidden.join nilWeight_180 (SymHidden.join nilWeight_240 (SymHidden.join nilWeight_300 (SymHidden.join nilWeight_360 (SymHidden.join nilWeight_420 (SymHidden.join nilWeight_480 nilWeight_528))))))))

theorem nilEdge_512 : between 0 512 (data0.validH) :=
  segment (by decide +kernel)

theorem nilEdge_1024 : between 512 1024 (data0.validH) :=
  segment (by decide +kernel)

theorem nilEdge_1536 : between 1024 1536 (data0.validH) :=
  segment (by decide +kernel)

theorem nilEdge_2048 : between 1536 2048 (data0.validH) :=
  segment (by decide +kernel)

theorem nilEdge_2560 : between 2048 2560 (data0.validH) :=
  segment (by decide +kernel)

theorem nilEdge_3072 : between 2560 3072 (data0.validH) :=
  segment (by decide +kernel)

theorem nilEdge_3584 : between 3072 3584 (data0.validH) :=
  segment (by decide +kernel)

theorem nilEdge_4096 : between 3584 4096 (data0.validH) :=
  segment (by decide +kernel)

theorem nilEdge_4300 : between 4096 4300 (data0.validH) :=
  segment (by decide +kernel)

theorem nilEdge_ : between 0 4300 (data0.validH) :=
  (SymHidden.join nilEdge_512 (SymHidden.join nilEdge_1024 (SymHidden.join nilEdge_1536 (SymHidden.join nilEdge_2048 (SymHidden.join nilEdge_2560 (SymHidden.join nilEdge_3072 (SymHidden.join nilEdge_3584 (SymHidden.join nilEdge_4096 nilEdge_4300))))))))

theorem nilExtra : small data0.extra = true := by decide +kernel

end SP03.SymPower.Constants
end
