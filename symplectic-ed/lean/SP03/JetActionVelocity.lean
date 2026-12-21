module
public import SP03.JetActionFrame
public import SP03.JetFrameSpanSolve
public import SP03.JetFrameLyapVelocity

/-! Realize every velocity satisfying the two scalar compatibility
conditions, keeping the prescribed simple pole. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2500000

theorem span_velocity {D L R : ComplexMat 4} {P Y : M ℂ} {q : B ℂ} {c : ℂ}
    (f : DiagPole.Frame L R DiagPole.e) (s : Shape P)
    (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace ≠ 0) (r : D * R = L * join P)
    (hq : P 2 1 * q = 1) (hR : P 2 2 = 0) (z : c ≠ 0)
    (hs : (Y 3 0)ᵀ = Y 3 0) (t : (Y 3 2 + q * (Y 2 0 - P 2 3 * Y 3 0)).trace = 0) :
    ∃ U X : Mat 4 F, critical U X ∧ low (-1) X ∧
      part (-1) X = c⁻¹ • (L * DiagPole.lead ℂ * Rᵀ) ∧
      DiagPhase.Jet U D (data L R (Y + c • (canonical P).linear)) := by
  obtain ⟨T, a, b, c₁, d, f₁, jj, ss, free, hj, hss, e⟩ := span s hq hR hs t
  obtain ⟨U, X, k, x, w⟩ := velocity f s hd ht r free z
  rw [e]
  exact frame_action f r z k x w a b c₁ d f₁ jj ss hj hss

#print axioms span_velocity
end SP03.Series.JetFrame
end
