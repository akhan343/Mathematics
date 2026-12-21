module
public import SP03.JetSecondActionSolve
public import SP03.JetRamify
public import SP03.JetFrameSpanCut

/-! A half-order pole on the prescribed ray. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix DiagPhase DiagPhase.FlowPole
set_option maxHeartbeats 2500000

theorem half_hit {d : Idx 4 → ℂ} {L R V : ComplexMat 4} {P : M ℂ} {q : B ℂ}
    (f : DiagPole.Frame L R DiagPole.e) (s : Shape P)
    (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace ≠ 0) (k : diagonal d * R=L*join P)
    (hq : P 2 1 * q = 1) (hR : P 2 2 = 0)
    (h₀ : ((canonical P).linear 3 2 + q * (canonical P).linear 2 0).trace = 0)
    (hs : spinSkew P q ≠ 0) (hp : spinSlope P q ≠ 0)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (w : pairing (L * DiagPole.lead ℂ * Rᵀ) V ≠ 0) :
    Hit (ray d V) (-1/2) (L * DiagPole.lead ℂ * Rᵀ) := by
  obtain ⟨Y,y⟩ := data_surj f V
  have hy : (Y 3 0)ᵀ ≠ Y 3 0 := fun t => w (y ▸ (pairing_iff f Y).mpr t)
  obtain ⟨r,U,X,hr,e,l,p,v⟩ := spin_velocity f s hd ht k hq hR hy h₀ hs hp
  rw [y] at v
  exact Jet.ramified_hit (a:=2) (b:=1) h hr (by norm_num) (by norm_num) e l p
    (by rw [show (2:ℚ)+1=3 by norm_num]; exact v)

#print axioms half_hit
end SP03.Series.JetFrame
end
