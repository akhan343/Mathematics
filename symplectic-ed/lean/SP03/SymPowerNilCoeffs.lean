module
public import SP03.SymPowerNilTerms
public import SP03.SymPowerIndex
public import SP03.SymPowerChart
public import SP03.SymPowerMoves

@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem nilCoeff_36 : between 0 36 (rowTest chart data0 false index) :=
  segment (by decide +kernel)

theorem nilCoeff_72 : between 36 72 (rowTest chart data0 false index) :=
  segment (by decide +kernel)

theorem nilCoeff_108 : between 72 108 (rowTest chart data0 false index) :=
  segment (by decide +kernel)

theorem nilCoeff_144 : between 108 144 (rowTest chart data0 false index) :=
  segment (by decide +kernel)

theorem nilCoeff_180 : between 144 180 (rowTest chart data0 false index) :=
  segment (by decide +kernel)

theorem nilCoeff_216 : between 180 216 (rowTest chart data0 false index) :=
  segment (by decide +kernel)

theorem nilCoeff_252 : between 216 252 (rowTest chart data0 false index) :=
  segment (by decide +kernel)

theorem nilCoeff_288 : between 252 288 (rowTest chart data0 false index) :=
  segment (by decide +kernel)

theorem nilCoeff_324 : between 288 324 (rowTest chart data0 false index) :=
  segment (by decide +kernel)

theorem nilCoeff_360 : between 324 360 (rowTest chart data0 false index) :=
  segment (by decide +kernel)

theorem nilCoeff_396 : between 360 396 (rowTest chart data0 false index) :=
  segment (by decide +kernel)

theorem nilCoeff_432 : between 396 432 (rowTest chart data0 false index) :=
  segment (by decide +kernel)

theorem nilCoeff_468 : between 432 468 (rowTest chart data0 false index) :=
  segment (by decide +kernel)

theorem nilCoeff_504 : between 468 504 (rowTest chart data0 false index) :=
  segment (by decide +kernel)

theorem nilCoeff_528 : between 504 528 (rowTest chart data0 false index) :=
  segment (by decide +kernel)

theorem nilCoeff_ : between 0 528 (rowTest chart data0 false index) :=
  (SymHidden.join nilCoeff_36 (SymHidden.join nilCoeff_72 (SymHidden.join nilCoeff_108 (SymHidden.join nilCoeff_144 (SymHidden.join nilCoeff_180 (SymHidden.join nilCoeff_216 (SymHidden.join nilCoeff_252 (SymHidden.join nilCoeff_288 (SymHidden.join nilCoeff_324 (SymHidden.join nilCoeff_360 (SymHidden.join nilCoeff_396 (SymHidden.join nilCoeff_432 (SymHidden.join nilCoeff_468 (SymHidden.join nilCoeff_504 nilCoeff_528))))))))))))))

end SP03.SymPower.Constants
end
