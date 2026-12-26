module
public import SP03.SymHiddenPolar
public import SP03.SymCompressTail

/-! The marked affine residue quotient satisfies all four odd cubic
reductions, with no chart, sign, rank or projection hypothesis.
Consequently the eleven invariant multipliers suffice for closure. -/
@[expose] public section
noncomputable section
namespace SP03.SymHidden
open Matrix SymmetricCut SymmetricCut.Compressed SymRank
open Series.Gauge.Plane.Pole.Compress
open _root_.SP03.SymmetricCut.Compressed.Pencil

set_option maxHeartbeats 2400000

theorem pixel_index : ∀ s : Fin 64,
    coord (Marked.pixel s).1 (Marked.pixel s).2 = s.val := by decide +kernel

theorem reconstruction (s : Fin 64) :
    assembled (Marked.movingVars Marked.chart) (Marked.pixel s).1 (Marked.pixel s).2 =
      Marked.reconstruct s := by
  rw [assembled_entry,pixel_index]
  rfl

theorem entries (r : ℕ) (h : r < 64) (t : ℕ) :
    quadraticRow (RingHom.id F) (Marked.movingVars Marked.chart) r t ∈ Marked.Tail.T := by
  let s : Fin 64 := ⟨r,h⟩
  obtain ⟨a,b⟩ := Marked.tail _ reconstruction (Marked.pixel s).1 (Marked.pixel s).2
  have m := components _ Marked.Tail.T _ _ a b t
  rw [pixel_index] at m
  exact m

theorem generated :
    LinearMap.range (Residue.P sample two) ≤ hull (Marked.fixedVars Marked.chart) (U Marked.chart) :=
  Marked.quadratic_generation Marked.chart two Marked.section_ok (RingHom.id F) entries

#print axioms entries
#print axioms generated
end SP03.SymHidden
