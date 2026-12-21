module
public import SP03.MarkIdeal

/-! Unconditional ten-parameter rank-four critical algebra with generic scheme length. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut
open Matrix Pencil
variable {m : ℕ} {d : Idx m → ℂ} {Y : ComplexMat m}
open PrimeFiber PrimeLift Compress
variable {R T : Type} [CommRing R] [CommRing T] {S : Set (Entry m)}


open Thin.Coordinate Module

theorem rank_four_dimension : measure support=edDegree 4 :=
  ten_dimension Verify.certificate

theorem rank_four :
    Fintype.card (Index support)=10 ∧ Fintype.card (Entry 4)=64 ∧
    Fintype.card (Reduced 4)=32 ∧ Nonempty (Compress.Chart (data support)) ∧
    ∀ t : Compress.Chart (data support), Module.Finite (Ground support) t.RingOf ∧
      (∀ i, t.rows i ∈ Window.words (Reduced 4) (Ground support) 2) ∧
      GenericCount 4 (finrank (Ground support) t.RingOf) :=
  ten Verify.certificate

end SP03.Series.Gauge.Plane.Pole.Cut
