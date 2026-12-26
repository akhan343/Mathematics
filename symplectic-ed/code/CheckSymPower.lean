import SP03.SymPowerNilData
import SP03.SymPowerPolarData
import SP03.SymPowerMoves
import SP03.SymPowerChart

/-! Negative controls for the two power certificates. Run this file
directly. It is separate from the proof's dependency graph. -/
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 10000000
set_option maxRecDepth 60000
set_option Elab.async false

-- Change one coefficient of the first column of x₁ z₀ by one unit.
def wrongEntry (d : Data) : Data :=
  { d with edge := fun i => if i = 0 then d.edge 0 + 1 else d.edge i }

-- The corresponding monomial has address 755.
example : chart.Q.sig 755 = chart.Q.key 528 0 := by decide +kernel
example : data0.quartic chart 755 = true := by decide +kernel
example : data1.quartic chart 755 = true := by decide +kernel
example : (wrongEntry data0).quartic chart 755 = false := by decide +kernel
example : (wrongEntry data1).quartic chart 755 = false := by decide +kernel

-- Move the inhomogeneous unit to the wrong pure-power coefficient.
def wrongTarget : Chart := { chart with pureX := chart.pureY }
example : Shift.finish maps data0 chart 429 = true := by decide +kernel
example : Shift.finish maps data1 chart 429 = true := by decide +kernel
example : Shift.finish maps data0 wrongTarget 429 = false := by decide +kernel
example : Shift.finish maps data1 wrongTarget 429 = false := by decide +kernel

-- Corrupt the exponent vector without changing the list of addresses.
def wrongLabel : Plan :=
  { chart.Q with orders := fun i => if i = 0 then chart.Q.orders 0 + 1 else chart.Q.orders i }
example : chart.Q.check 0 = true := by decide +kernel
example : wrongLabel.check 0 = false := by decide +kernel

end SP03.SymPower.Constants
