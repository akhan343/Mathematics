module
public import SP03.SymPowerPolarData
public import SP03.SymPowerIndex
public import SP03.SymPowerChart
public import SP03.SymPowerMoves

@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem polarWeight_60 : between 0 60 (data1.validW chart) :=
  segment (by decide +kernel)

theorem polarWeight_120 : between 60 120 (data1.validW chart) :=
  segment (by decide +kernel)

theorem polarWeight_180 : between 120 180 (data1.validW chart) :=
  segment (by decide +kernel)

theorem polarWeight_240 : between 180 240 (data1.validW chart) :=
  segment (by decide +kernel)

theorem polarWeight_300 : between 240 300 (data1.validW chart) :=
  segment (by decide +kernel)

theorem polarWeight_360 : between 300 360 (data1.validW chart) :=
  segment (by decide +kernel)

theorem polarWeight_420 : between 360 420 (data1.validW chart) :=
  segment (by decide +kernel)

theorem polarWeight_480 : between 420 480 (data1.validW chart) :=
  segment (by decide +kernel)

theorem polarWeight_528 : between 480 528 (data1.validW chart) :=
  segment (by decide +kernel)

theorem polarWeight_ : between 0 528 (data1.validW chart) :=
  (SymHidden.join polarWeight_60 (SymHidden.join polarWeight_120 (SymHidden.join polarWeight_180 (SymHidden.join polarWeight_240 (SymHidden.join polarWeight_300 (SymHidden.join polarWeight_360 (SymHidden.join polarWeight_420 (SymHidden.join polarWeight_480 polarWeight_528))))))))

theorem polarEdge_512 : between 0 512 (data1.validH) :=
  segment (by decide +kernel)

theorem polarEdge_1024 : between 512 1024 (data1.validH) :=
  segment (by decide +kernel)

theorem polarEdge_1536 : between 1024 1536 (data1.validH) :=
  segment (by decide +kernel)

theorem polarEdge_2048 : between 1536 2048 (data1.validH) :=
  segment (by decide +kernel)

theorem polarEdge_2560 : between 2048 2560 (data1.validH) :=
  segment (by decide +kernel)

theorem polarEdge_3072 : between 2560 3072 (data1.validH) :=
  segment (by decide +kernel)

theorem polarEdge_3584 : between 3072 3584 (data1.validH) :=
  segment (by decide +kernel)

theorem polarEdge_4096 : between 3584 4096 (data1.validH) :=
  segment (by decide +kernel)

theorem polarEdge_4300 : between 4096 4300 (data1.validH) :=
  segment (by decide +kernel)

theorem polarEdge_ : between 0 4300 (data1.validH) :=
  (SymHidden.join polarEdge_512 (SymHidden.join polarEdge_1024 (SymHidden.join polarEdge_1536 (SymHidden.join polarEdge_2048 (SymHidden.join polarEdge_2560 (SymHidden.join polarEdge_3072 (SymHidden.join polarEdge_3584 (SymHidden.join polarEdge_4096 polarEdge_4300))))))))

theorem polarExtra : small data1.extra = true := by decide +kernel

end SP03.SymPower.Constants
end
