module
public import SP03.JetActionTrace
public import SP03.JetActionVelocity

/-! Realization of a moving conic cut on an exact free ray. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix DiagPhase DiagPhase.FlowPole
set_option maxHeartbeats 2500000

theorem moving_example {d : Idx 4 → ℂ} {V L R : ComplexMat 4} {u : ℂ} {P : M ℂ} {q : B ℂ}
    (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) (v : SimpleCut d V u)
    (f : DiagPole.Frame L R DiagPole.e) (s : Shape P)
    (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace ≠ 0)
    (r : diagonal d * R = L * join P) (l : L * DiagPole.lead ℂ * Rᵀ = AlgBridge.chart d Complex.I 1 u)
    (hq : P 2 1 * q = 1) (hR : P 2 2 = 0)
    (w : ((canonical P).linear 3 2 + q * (canonical P).linear 2 0).trace ≠ 0) :
    MovingExample d := by
  obtain ⟨Z,c,z,hs,t,b,k⟩ := choose_velocity a h v f l w
  obtain ⟨U,X,j,x,p,w'⟩ := span_velocity f s hd ht r hq hR z hs t
  rw [l] at p
  exact ⟨_,u,b,k,term_from_jet a b (inv_ne_zero z) j x p w'⟩

#print axioms moving_example
end SP03.Series.JetFrame
end
