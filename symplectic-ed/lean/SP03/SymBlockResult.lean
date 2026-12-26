module
public import SP03.SymBlockTransfer
public import SP03.SymBlockCover
public import SP03.SymBlockData

/-! All sixteen numerical inverses and the coverage of all omitted
triples are checked. Only the entry identifications remain in degree three. -/
@[expose] public section
noncomputable section
namespace SP03.SymBoundary
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace Tail.Cubic
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

theorem route0 : Routed Part0.blocks slots0 Part0.routes = true := by decide +kernel
theorem route1 : Routed Part1.blocks slots1 Part1.routes = true := by decide +kernel

structure BlockChecks (L : Lists) (p : Bool) (blocks : ℕ → Block) : Prop where
  coefficients : ∀ i : Fin 8, Agrees L p (blocks i.val)
  later : L.Later p

theorem nil_checks (h : BlockChecks ordinary false Part0.blocks) : ordinary.Checks false :=
  ⟨h.later,by_blocks _ _ Part0.tests cover0 route0 h.coefficients⟩

theorem polar_checks (h : BlockChecks mixed true Part1.blocks) : mixed.Checks true :=
  ⟨h.later,by_blocks _ _ Part1.tests cover1 route1 h.coefficients⟩

#print axioms nil_checks
#print axioms polar_checks
end Tail.Cubic
end SP03.SymBoundary
end
