module
public import SP03.JetSecondActionFrame
public import SP03.JetFrameCurve
public import SP03.JetFrameSpinSolve

/-! A critical pair for a quadratic data jet matching any nonsymmetric
test block, up to a nonzero scaling of the velocity. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2500000

theorem spin_velocity {D L R : ComplexMat 4} {P Y : M ℂ} {q : B ℂ}
    (f : DiagPole.Frame L R DiagPole.e) (s : Shape P)
    (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace ≠ 0) (d : D*R=L*join P)
    (hq : P 2 1 * q = 1) (hR : P 2 2 = 0) (hy : (Y 3 0)ᵀ ≠ Y 3 0)
    (h₀ : ((canonical P).linear 3 2 + q * (canonical P).linear 2 0).trace = 0)
    (hs : spinSkew P q ≠ 0) (hp : spinSlope P q ≠ 0) :
    ∃ (r : ℂ) (U X : Mat 4 F), r ≠ 0 ∧ critical U X ∧ low (-1) X ∧
      part (-1) X = L * DiagPole.lead ℂ * Rᵀ ∧ low 3 (U-(datum D + mono 2 (r • data L R Y))) := by
  obtain ⟨r,T,T',a,b,c,d₀,f₀,u,v,a',b',c',d',f',j',v',hr,h,h',hu,hv,hj,hv',z,z'⟩ :=
    spin_solve s hq hR hy h₀ hs hp
  obtain ⟨U,X,k,x,j⟩ := curve f s hd ht d h h'
  obtain ⟨U',X',k',x',p,t⟩ := Second.spin_action f d k x j hu hv hj hv' z z'
  exact ⟨r,U',X',hr,k',x',p,t⟩

#print axioms spin_velocity
end SP03.Series.JetFrame
end
