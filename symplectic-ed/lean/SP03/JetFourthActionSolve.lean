module
public import SP03.JetFourthActionCorrected
public import SP03.JetTraceShell
public import SP03.JetFrameTraceSolve
public import SP03.JetHalfHit

/-! A trace contact gives an exact pole of order three quarters on a
free ray. The quadratic shear error enters before the last linear solve. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix DiagPhase DiagPhase.FlowPole
set_option maxHeartbeats 3500000

theorem trace_velocity {D L R : ComplexMat 4} {P Y : M ℂ} {q : B ℂ}
    (f : DiagPole.Frame L R DiagPole.e) (k : D*R=L*join P)
    (s : Shape P) (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace=0)
    (ht' : (spinDir P q 1 1).trace≠0) (h : tLeft P P=0)
    (h' : tLeft P (spinDir P q) + tLeft (spinDir P q) P=0)
    (hq : P 2 1*q=1) (hR : P 2 2=0) (hy : (Y 3 0)ᵀ ≠ Y 3 0)
    (h₀ : TraceFlow.tau P q (traceL P q)=0)
    (hx : TraceFlow.lin P q≠0) (hz : TraceFlow.quad P q≠0) (hg : TraceFlow.radial P q≠0) :
    ∃ (r b : ℂ) (U X : Mat 4 F), r≠0 ∧ b≠0 ∧ critical U X ∧ low (-3) X ∧
      part (-3) X = r⁻¹ • (L*DiagPole.lead ℂ*Rᵀ) ∧ low 5 (U-(datum D+mono 4 (b • data L R Y))) := by
  obtain ⟨r,V,W,X,v₂,nr,t,v,x,w⟩ := TraceFlow.solve f s hq hR hy h₀ hx hz hg
  obtain ⟨H₂,J,j,e⟩ := trace_shell f k s hd ht ht' h h' (spinDir_free s hq hR) t v x nr
  have m : (J + Normalize.error H₂ v₂) 3 0 = 0 := by
    rw [Matrix.add_apply,j,Normalize.error_block,zero_add]
  obtain ⟨μ,b,C,A,B₁,A₂,B₂,A₃,B₃,A₄,B₄,v₃,v₄,nb,a,l,p,l₂,p₂,l₃,p₃,l₄,p₄,
    s₂,s₃,s₄,y,g,y',g'⟩ := w _ m
  obtain ⟨U,k₀,j₀⟩ := e μ C a
  rw [show C + (J + Normalize.error H₂ v₂) + μ • (traceK P q V + r • traceN P q X) =
      C + J + μ • (traceK P q V + r • traceN P q X) + Normalize.error H₂ v₂ by abel] at g'
  obtain ⟨U',X',k',l',p',j'⟩ :=
    Fourth.action_before f k k₀ j₀ l p l₂ p₂ l₃ p₃ l₄ p₄ s₂ s₃ s₄ y g y' g'
  exact ⟨r,b,U',X',nr,nb,k',l',p',j'⟩

theorem trace_hit {d : Idx 4 → ℂ} {L R V : ComplexMat 4} {P : M ℂ} {q : B ℂ}
    (f : DiagPole.Frame L R DiagPole.e) (k : diagonal d*R=L*join P)
    (s : Shape P) (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace=0)
    (ht' : (spinDir P q 1 1).trace≠0) (h : tLeft P P=0)
    (h' : tLeft P (spinDir P q) + tLeft (spinDir P q) P=0)
    (hq : P 2 1*q=1) (hR : P 2 2=0)
    (h₀ : TraceFlow.tau P q (traceL P q)=0)
    (hx : TraceFlow.lin P q≠0) (hz : TraceFlow.quad P q≠0) (hg : TraceFlow.radial P q≠0)
    (a : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (w : pairing (L*DiagPole.lead ℂ*Rᵀ) V ≠ 0) :
    Hit (ray d V) (-3/4) (L*DiagPole.lead ℂ*Rᵀ) := by
  obtain ⟨Y,y⟩ := data_surj f V
  have hy : (Y 3 0)ᵀ ≠ Y 3 0 := fun t => w (y ▸ (pairing_iff f Y).mpr t)
  obtain ⟨r,b,U,X,nr,nb,k',l,p,j⟩ :=
    trace_velocity f k s hd ht ht' h h' hq hR hy h₀ hx hz hg
  rw [y] at j
  have t := Jet.ramified_hit (a:=4) (b:=1) a nb (by norm_num) (by norm_num) k' l p
    (by rw [show (4:ℚ)+1=5 by norm_num]; exact j)
  exact t.scale (inv_ne_zero nr)

#print axioms trace_velocity
#print axioms trace_hit
end SP03.Series.JetFrame
end
