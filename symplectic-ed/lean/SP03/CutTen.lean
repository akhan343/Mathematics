module
public import SP03.CutIdeal

/-! A ten-coordinate test for rank four, conditional on explicit prime-field ideal memberships. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut
open Matrix Pencil
variable {m : ℕ} {d : Idx m → ℂ} {Y : ComplexMat m}
open PrimeFiber PrimeLift Compress
variable {R T : Type} [CommRing R] [CommRing T] {S : Set (Entry m)}


open Thin.Coordinate Module

def support : Finset (Entry 4) :=
  Finset.univ.filter fun e => e.1 = e.2 ∨
    e.1 = Sum.inl 3 ∧ (e.2 = Sum.inl 0 ∨ e.2 = Sum.inl 1)

def witness : Mat 4 ℤ := diagonal (Sum.elim ![1,5,12,70] ![23,68,83,37])

theorem kept (i : Idx 4) : (i,i) ∈ support := by simp [support]

theorem supported (i j : Idx 4) (h : (i,j)∉support) : witness i j=0 :=
  diagonal_apply_ne _ fun e => h (e ▸ kept j)

theorem size : Fintype.card (Index support)=10 := by
  rw [Fintype.card_coe]
  decide +kernel

def Check : Prop := Powers 1009 4 support witness
theorem ten_dimension (h : Check) : measure support=edDegree 4 := by
  let : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  exact Thin.Coordinate.dimension _ fun _ v => (length (powers_test h) supported v).2

theorem ten (h : Check) :
    Fintype.card (Index support)=10 ∧ Fintype.card (Entry 4)=64 ∧
    Fintype.card (Reduced 4)=32 ∧ Nonempty (Compress.Chart (data support)) ∧
    ∀ t : Compress.Chart (data support), Module.Finite (Ground support) t.RingOf ∧
      (∀ i, t.rows i ∈ Window.words (Reduced 4) (Ground support) 2) ∧
      GenericCount 4 (finrank (Ground support) t.RingOf) := by
  refine ⟨size,by simp [Entry,Idx],Fintype.card_fin _,charts _ kept,fun t => ?_⟩
  have e : finrank (Ground support) t.RingOf = edDegree 4 := t.dimension.trans (ten_dimension h)
  refine ⟨?_,fun i => t.preserve _ (Thin.two_steps _ 0 i),generic_iff_degree.mpr e.symm⟩
  apply Module.finite_of_finrank_pos
  rw [e]
  exact (degree_bounds 4).1

end SP03.Series.Gauge.Plane.Pole.Cut
