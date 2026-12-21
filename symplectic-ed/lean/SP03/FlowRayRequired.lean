module
public import SP03.FlowRayEdge

/-! Every representative needs a nonvanishing coefficient at the edge of the linear window. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss BoundaryRoute Gauge.Plane.Pole
set_option maxHeartbeats 2500000
variable {d : I → ℂ} {V : M}

open AlgBridge
variable {X : HF} {q : ℚ} {e α : ℂ} {L : M}

theorem required (h : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (c : critical (ray d V) X) (l : low q X) (r : part q X=α • L)
    (z : α≠0) (w : L≠0) (n : e*e= -1) (s : J * L=e • L) :
    part (q+1) X ≠ 0 := by
  refine edge_ne c (mono_low 1 V) one_pos l (by rw [part_mono]; exact h) ?_ n ?_
  · rw [r]
    exact smul_ne_zero z w
  change J * part q X = _
  rw [r,Matrix.mul_smul,s,smul_comm]

theorem required_fixed (a : AlgebraicIndependent ℚ d) (v : FreeRay d V)
    (i : Kind) (c : critical (ray d V) X) (l : low (rateL (rep i)) X)
    (r : part (rateL (rep i)) X=α • standard d i) (z : α≠0) :
    0 < rateL (rep i)+1 ∧ part (rateL (rep i)+1) X ≠ 0 := by
  have t := valid a true true (rep i)
  refine ⟨?_,required (v.joint a) c l r z t.1.nz (sq_phase true) t.2⟩
  rcases i with i|i|i <;> norm_num [rep,rateL]

theorem required_moving (a : AlgebraicIndependent ℚ d) (v : FreeRay d V)
    (u : ℂ) (c : critical (ray d V) X) (l : low (-1) X)
    (r : part (-1) X=α • chart d Complex.I 1 u) (z : α≠0) :
    part 0 X ≠ 0 := by
  have t := chart_direction a Complex.I_mul_I (one_pow 2) u
  simpa using required (v.joint a) c l r z t.1.nz Complex.I_mul_I t.2

#print axioms required_fixed
#print axioms required_moving

end SP03.Series.DiagPhase.FlowPole
end
