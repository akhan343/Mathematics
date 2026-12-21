module
public import SP03.JetFrameLyapParts
public import SP03.CaseFlowJet

/-! A variation of the nine unrestricted blocks, preserving the polar shell. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2500000

structure FreeBlocks (T : M ℂ) : Prop where
  col : ∀ i, T i 0 = 0
  row : ∀ i, T 3 i = 0

def swept (P T : M ℂ) : M F := putM P + parameter • putM T

theorem swept_shape {P T : M ℂ} (s : Shape P) (h : FreeBlocks T) : Shape (swept P T) := by
  constructor
  · intro i
    change putB (P i 0) + parameter • putB (T i 0) = _
    rw [s.col,h.col,map_zero,smul_zero,add_zero]
    fin_cases i <;> simp [-RingHom.mapMatrix_apply]
  intro i
  change putB (P 3 i) + parameter • putB (T 3 i) = _
  rw [s.row,h.row,map_zero,smul_zero,add_zero]
  fin_cases i <;> simp [-RingHom.mapMatrix_apply]

theorem swept_over (P T : M ℂ) : OverM P (swept P T) := by
  rw [over_join,swept,join_add,join_smul,← put_join,← put_join,DiagPole.shrinking]
  exact (DiagPhase.Jet.linear (join P) (join T)).now

end SP03.Series.JetFrame
end
