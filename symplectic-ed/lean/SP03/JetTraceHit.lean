module
public import SP03.JetSpotTraceLift
public import SP03.JetFourthActionSolve
public import SP03.JetSpotTraceIdentities
public import SP03.JetTraceLeft

/-! Lifting each of the four trace contacts to the free ray. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot.Trace
open Matrix JetFrame
set_option maxHeartbeats 3500000

open DiagPhase DiagPhase.FlowPole
variable {d : Idx 4 → ℂ} {u : ℂ} {V : ComplexMat 4}

theorem Contact.hit (w : Contact d u) (a : AlgebraicIndependent ℚ d)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (r : pairing (AlgBridge.chart d Complex.I 1 u) V ≠ 0) :
    Hit (ray d V) (-3/4) (AlgBridge.chart d Complex.I 1 u) := by
  obtain ⟨L,R,f,s,k,t,q,z⟩ := to_frame a w.chart w.detF
  obtain ⟨sym,e,b,j⟩ := trace_identities w.detF
  obtain ⟨x,y⟩ := trace_left s q sym e b j
  have m := TraceFlow.traceL_tau q w.det w.trace e b j
  rw [← t] at r ⊢
  exact trace_hit f k s w.det w.trace w.slope x y q z m w.linear w.quadratic w.radial h r

#print axioms Contact.hit

end SP03.Series.JetSpot.Trace
end
