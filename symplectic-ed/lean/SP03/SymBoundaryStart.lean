module
public import SP03.SymBoundaryTable
public import SP03.SymBoundaryCoeffs
public import SP03.SymBoundaryNil
public import SP03.SymBoundaryPolar

/-! Certified starting tables for both projective tests. -/
@[expose] public section
noncomputable section
namespace SP03.SymBoundary
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

abbrev survivors := words Tables.cols
def firstTable (p : Bool) : Coeff 32 400 F :=
  multTable Tables.idx (if p then Tables.rem1 else Tables.rem0)

theorem first (p : Bool) : Table Marked.chart p 1 (fun i : Fin 32 => X i)
    survivors (firstTable p) := by
  cases p
  · exact table Tables.frames Tables.shape_ok Tables.equations Tables.elim0
  · exact table Tables.frames Tables.shape_ok Tables.equations Tables.elim1

theorem start (p : Bool) : Chain Marked.chart p 2 survivors :=
  Chain.next (linear p) (first p)

#print axioms first
#print axioms start
end SP03.SymBoundary
end
