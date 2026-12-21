module
public import SP03.JetSpotTest
public import SP03.JetFrameMark

/-! The two reductions at the mark with z = 0 for the same sample
as the ordinary angular tests. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

theorem check_mark (i : K) (h : i=4 ∨ i=13) :
    safe i 0 ∧ spinSlope (grid i 0) (qq i 0) ≠ 0 ∧ markGap (grid i 0) (qq i 0) ≠ 0 := by
  rcases h with rfl|rfl <;>
    simp only [safe,markGap,markThird,markAngle,markSecond,markBase,markLeft,markF,markV,
      spinSlope,linearDeriv,quadDeriv,derivPlan,derivS,derivZ,canonical,baseS,baseZ,
      Jet.lyapRight,Jet.lyapLeft,qq,grid,ss,Matrix.inv_def,Ring.inverse_eq_inv,
      adjugate_fin_two,det_fin_two,trace_fin_two] <;>
    decide +kernel

#print axioms check_mark
end SP03.Series.JetSpot
end
