module
public import SP03.SymCubicResult

/-! At a common zero of the homogeneous equations, control of pure
powers modulo earlier coordinates suffices to eliminate them in turn. -/
@[expose] public section
noncomputable section
namespace SP03.SymFlag
open SymBoundary SymBoundary.Tail
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def axes (m : ℕ) : Ideal R :=
  Ideal.span {v | ∃ i : Letter, 1 ≤ i.val ∧ i.val ≤ m ∧ v = X i}

def cut (p : Bool) (d m : ℕ) : Submodule F R :=
  valid Marked.chart p d ⊔ (axes m).restrictScalars F

end SP03.SymFlag
end
