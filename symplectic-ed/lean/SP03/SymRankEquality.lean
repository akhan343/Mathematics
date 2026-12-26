module
public import SP03.SymSpectrumResult
public import SP03.SymHiddenComplete

/-! Equality in both bounds at the marked prime. A smaller projected
space would transfer a strict improvement to characteristic zero,
contradicting the simultaneous lower bound. The dimension estimate
through degree five must consequently be sharp as well. -/
@[expose] public section
noncomputable section
namespace SP03.SymRank
open Module SymmetricCut SymmetricCut.Compressed SymmetricCut.Compressed.Pencil
open SymmetricCut.Place.TracePole
set_option maxHeartbeats 2000000

abbrev imageSpace := LinearMap.range (Residue.P sample two)

theorem necessary (clear : Exclusion Place.TracePole.marked) {n : ℕ}
    (span : Place.RankAtMost (data sample) n) : 3652 ≤ n := by
  obtain ⟨x,a,_,_⟩ := independent_on_open (P:=fun _ : Params => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  exact (SymmetricCut.lower a).trans (Place.TracePole.lift eight Spectrum.marked_law clear span a)

theorem sharp (clear : Exclusion Place.TracePole.marked)
    (base : finrank k (U Marked.chart) ≤ 3423) (r : Inputs Marked.chart) :
    Module.Finite k imageSpace ∧ finrank k imageSpace = 3652 ∧
    finrank k (U Marked.chart) = 3423 := by
  obtain ⟨W,f,w,d⟩ := close_rows r First.nonzero Last.nonzero
  have inc : imageSpace ≤ W := SymHidden.generated.trans w
  let finite : Module.Finite k imageSpace :=
    Module.Finite.of_injective (Submodule.inclusion inc) (Submodule.inclusion_injective inc)
  have lo : 3652 ≤ finrank k imageSpace := necessary clear (rank_at_most _ (Residue.P_cut two) imageSpace le_rfl le_rfl)
  have hi : finrank k imageSpace ≤ finrank k (U Marked.chart) + 220 + 9 :=
    (Submodule.finrank_mono inc).trans d
  exact ⟨finite, by omega, by omega⟩

#print axioms sharp
end SP03.SymRank
end
