module
public import SP03.DiagPhaseThrough
public import SP03.PolarRows

/-! A subspace of data velocities without any base point on the eight conics. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 2500000

variable {d : I → ℂ} {X W : M}
open BoundaryRoute

def speeds (d : I → ℂ) (X : M) : Submodule ℂ M :=
  Submodule.span ℂ {U | ∃ (o : Bool) (S H T : M), skew S ∧
    diagonal d = AlgBridge.turn o X + J * AlgBridge.turn o X * S ∧ lie H ∧ skew T ∧
    U = AlgBridge.turn o (velocity (AlgBridge.turn o X) S H T)}

theorem no_base (a : AlgebraicIndependent ℚ d) (c : critical (diagonal d) X)
    (h : AlgBridge.Sector d W) : ∃ U ∈ speeds d X, pairing W U ≠ 0 := by
  obtain ⟨w,o,e,n,s⟩ := h
  have r : critical (diagonal d) (AlgBridge.turn o X) := by
    cases o
    · exact c
    simpa [AlgBridge.turn] using Projective.transpose_critical c
  obtain ⟨x,S,⟨l,k⟩,_⟩ := normal_iff.mp r
  obtain ⟨H,T,y,t,m⟩ := meets a n s (turn_direction o w) x l k
  refine ⟨_,Submodule.subset_span ⟨o,S,H,T,l,k,y,t,rfl⟩,?_⟩
  cases o
  · exact m
  simp only [AlgBridge.turn,ite_true,pairing,transpose_transpose] at m ⊢
  rwa [← transpose_mul,trace_transpose,trace_mul_comm]

abbrev Conic := Bool × Bool × Bool

def test (d : I → ℂ) (p : Conic) (U : M) :=
  let e := phaseBit p.2.1
  let t := signBit p.2.2
  (middle d U p.1 e t)^2 - topCoeff d U p.1 e t * bottom d U p.1 e t

theorem oriented {e : ℂ} (o : Bool) (n : e*e= -1)
    (h : Direction d W ∧ J*W=e • W) : AlgBridge.Sector d (AlgBridge.turn o W) :=
  ⟨turn_direction _ h.1,o,e,n,by rw [AlgBridge.turn_turn]; exact h.2⟩

theorem top_direction (a : AlgebraicIndependent ℚ d) (p : Conic) :
    AlgBridge.Sector d (AlgBridge.turn p.1
      (family d (phaseBit p.2.1) (signBit p.2.2) (-1) Complex.I 0)) := by
  apply oriented p.1 (sq_phase p.2.1)
  apply (conic_direction_iff a (sq_phase p.2.1)).mpr
  exact ⟨_,_,_,_,sq_sign p.2.2,by norm_num [Complex.I_sq],Or.inl (by simp),rfl⟩

theorem test_nonzero (a : AlgebraicIndependent ℚ d) (c : critical (diagonal d) X)
    (p : Conic) : ∃ U ∈ speeds d X, test d p U ≠ 0 := by
  obtain ⟨o,i,k⟩ := p
  let e := phaseBit i
  let t := signBit k
  obtain ⟨U,h,j⟩ := no_base a c (top_direction a (o,i,k))
  change topCoeff d U o e t ≠ 0 at j
  let u := -(middle d U o e t) / topCoeff d U o e t
  obtain ⟨V,hv,g⟩ := no_base a c (oriented o (sq_phase i)
    (chart_direction a (sq_phase i) (sq_sign k) u))
  change pairing (projective d o e t u) V ≠ 0 at g
  rw [chart_form] at g
  by_contra! m
  have z := m U h
  have y := m V hv
  have b := m (U+V) (Submodule.add_mem _ h hv)
  have f (x y z : ℂ) : BoundaryRoute.form d (U+V) o e t x y z =
      BoundaryRoute.form d U o e t x y z+BoundaryRoute.form d V o e t x y z := by
    simp [BoundaryRoute.form,pairing,Matrix.mul_add,trace_add]
  simp only [test,topCoeff,bottom,middle,show phaseBit i=e from rfl,show signBit k=t from rfl,f] at z y b
  apply g
  unfold u
  field_simp
  unfold middle topCoeff bottom
  linear_combination (BoundaryRoute.form d V o e t (-1) Complex.I 0)*z -
    (BoundaryRoute.form d U o e t (-1) Complex.I 0)*(b-z-y)

end SP03.Series.DiagPhase
end
