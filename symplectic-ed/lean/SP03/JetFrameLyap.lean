module
public import SP03.JetFrameLyapReduction
public import SP03.JetFrameRealize

/-! Shell realization with no prescribed symmetric blocks and reduction of the frame expansions. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2500000

variable {L R : ComplexMat 4} {d : Idx 4 → ℂ} {D : M ℂ}

theorem realizes_shape (f : DiagPole.Frame L R DiagPole.e) (s : Shape D)
    (hd : (D 1 1).det ≠ 0) (ht : (D 1 1).trace ≠ 0)
    (c : diagonal d * R = L * join D) :
    DiagPole.Realizes d (L * DiagPole.lead ℂ * Rᵀ) :=
  realizes f (canonical_valid hd ht) (by rw [canonical_finite s,c])

#print axioms canonical_lift
#print axioms realizes_shape

end SP03.Series.JetFrame
end
