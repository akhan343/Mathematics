module
public import SP03.JetSpotTest

/-! Eight distinct nonmarked residues with zero angular velocity and both
next-order tests nonzero, for the two images of the imaginary unit. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000

def angles : Fin 8 → K := ![3,5,6,7,10,11,12,14]

theorem angles_inj : Function.Injective angles := by
  intro a b
  exact (by decide +kernel : ∀ a b, angles a = angles b → a = b) a b

private theorem checks : ∀ j : Fin 8, good 4 (angles j) ∧ good 13 (angles j) := by
  simp only [good,safe,axis,spinSkew,spinSlope,linearDeriv,derivPlan,derivS,derivZ,
    canonical,baseS,baseZ,Jet.lyapRight,Jet.lyapLeft,qq,grid,ss,
    Matrix.inv_def,Ring.inverse_eq_inv,adjugate_fin_two,det_fin_two,trace_fin_two]
  decide +kernel

theorem check_all (i : K) (h : i=4 ∨ i=13) (j : Fin 8) : good i (angles j) := by
  rcases h with rfl|rfl
  · exact (checks j).1
  exact (checks j).2

#print axioms angles_inj
#print axioms check_all
end SP03.Series.JetSpot
end
