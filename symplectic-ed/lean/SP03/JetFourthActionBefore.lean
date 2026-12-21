module
public import SP03.JetFourthActionDiag
public import SP03.JetFrameCubeBlock

/-! Input to the normalization of a trace-zero critical pair. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2500000

def Before (L R : ComplexMat 4) (U : Mat 4 F) (c : ℂ) (H₂ : B ℂ) :=
  ∃ (P Y : M F) (H : B F) (r : F), Jet.OverCoeff c r ∧ c ≠ 0 ∧
    Diff 1 H 0 ∧ readTwo H = H₂ ∧ H.det ≠ 0 ∧ low 0 (join Y) ∧ (∀ i, Y 0 i = 0) ∧
    U = data (DiagPole.put L) (DiagPole.put R) (diagLift H * P) ∧
    critical (data (DiagPole.put L) (DiagPole.put R) P)
      (basis (DiagPole.put L) (DiagPole.put R)
        ((r*parameter^3)⁻¹ • Plan.lead + parameter⁻¹ • Y))

end SP03.Series.JetFrame
end
