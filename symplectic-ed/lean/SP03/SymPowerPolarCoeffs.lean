module
public import SP03.SymPowerPolarTerms
public import SP03.SymPowerIndex
public import SP03.SymPowerChart
public import SP03.SymPowerMoves

@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem polarCoeff_36 : between 0 36 (rowTest chart data1 true index) :=
  segment (by decide +kernel)

theorem polarCoeff_72 : between 36 72 (rowTest chart data1 true index) :=
  segment (by decide +kernel)

theorem polarCoeff_108 : between 72 108 (rowTest chart data1 true index) :=
  segment (by decide +kernel)

theorem polarCoeff_144 : between 108 144 (rowTest chart data1 true index) :=
  segment (by decide +kernel)

theorem polarCoeff_180 : between 144 180 (rowTest chart data1 true index) :=
  segment (by decide +kernel)

theorem polarCoeff_216 : between 180 216 (rowTest chart data1 true index) :=
  segment (by decide +kernel)

theorem polarCoeff_252 : between 216 252 (rowTest chart data1 true index) :=
  segment (by decide +kernel)

theorem polarCoeff_288 : between 252 288 (rowTest chart data1 true index) :=
  segment (by decide +kernel)

theorem polarCoeff_324 : between 288 324 (rowTest chart data1 true index) :=
  segment (by decide +kernel)

theorem polarCoeff_360 : between 324 360 (rowTest chart data1 true index) :=
  segment (by decide +kernel)

theorem polarCoeff_396 : between 360 396 (rowTest chart data1 true index) :=
  segment (by decide +kernel)

theorem polarCoeff_432 : between 396 432 (rowTest chart data1 true index) :=
  segment (by decide +kernel)

theorem polarCoeff_468 : between 432 468 (rowTest chart data1 true index) :=
  segment (by decide +kernel)

theorem polarCoeff_504 : between 468 504 (rowTest chart data1 true index) :=
  segment (by decide +kernel)

theorem polarCoeff_528 : between 504 528 (rowTest chart data1 true index) :=
  segment (by decide +kernel)

theorem polarCoeff_ : between 0 528 (rowTest chart data1 true index) :=
  (SymHidden.join polarCoeff_36 (SymHidden.join polarCoeff_72 (SymHidden.join polarCoeff_108 (SymHidden.join polarCoeff_144 (SymHidden.join polarCoeff_180 (SymHidden.join polarCoeff_216 (SymHidden.join polarCoeff_252 (SymHidden.join polarCoeff_288 (SymHidden.join polarCoeff_324 (SymHidden.join polarCoeff_360 (SymHidden.join polarCoeff_396 (SymHidden.join polarCoeff_432 (SymHidden.join polarCoeff_468 (SymHidden.join polarCoeff_504 polarCoeff_528))))))))))))))

end SP03.SymPower.Constants
end
