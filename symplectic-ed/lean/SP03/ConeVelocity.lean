module
public import SP03.ConeDifferential
public import SP03.CaseFlowThrough

/-! Leading coefficients on the conics are insensitive to derivations fixing a general
incidence velocity, even if that velocity is constrained by a singular point. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation
open Matrix Gauge.Plane.Pole AlgBridge DiagPhase BoundaryRoute
set_option maxHeartbeats 2800000

variable {d : Idx 4 → ℂ} {X A E W : M} {δ : Derv} {Z Y : HF} {q p : ℚ}

theorem diag_fixed (r : ∀ i, δ (d i)=0) : md δ (diagonal d)=0 := by
  ext i j
  by_cases e : i=j
  · subst j; simp [md,r]
  simp [md,diagonal_apply_ne _ e]

theorem stable (c : critical (diagonal d) X) (r : ∀ i, δ (d i)=0) (x : md δ X=0)
    (h : A ∈ speeds d X) : md δ A ∈ speeds d X := by
  obtain ⟨g,S,⟨s,k⟩,_⟩ := normal_iff.mp c
  have b : md δ S=0 := by
    have l : S = -residual (diagonal d) X := by rw [multiplier_extract g k s,neg_neg]
    have o : md δ (residual (diagonal d) X)=0 := by
      simp only [residual,md_mul,md_std,md_tr,md_sub0,diag_fixed r,x,sub_zero,
        transpose_zero,Matrix.zero_mul,Matrix.mul_zero,zero_add]
    rw [l,show md δ (-residual (diagonal d) X) = -md δ (residual (diagonal d) X) by
      ext; simp [md],o,neg_zero]
  obtain ⟨H,T,v,u,rfl⟩ := available s g k h
  have l : lie (md δ H) := by
    have z := congrArg (md δ) (show Hᵀ * DiagPhase.J + DiagPhase.J * H = 0 from v)
    simpa only [lie,DiagPhase.J,md_add,md_mul,md_tr,md_std,Matrix.zero_mul,Matrix.mul_zero,
      zero_add,add_zero,md_nil] using z
  have t : skew (md δ T) := by
    rw [skew,← md_tr,u]
    ext; simp [md]
  apply Submodule.subset_span
  refine ⟨false,S,md δ H,md δ T,s,k,l,t,?_⟩
  simp only [AlgBridge.turn,Bool.false_eq_true,ite_false,DiagPhase.velocity,DiagPhase.J,md_add,md_mul,
    md_std,x,b,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]

theorem annihilates (c : critical (BoundaryRoute.input d Y) Z) (v : low p Y) (j : low q Z)
    (r : ∀ i, δ (d i)=0) (z : md δ (part p Y)=0)
    (θ : Derv) (t : ∀ i, θ (d i)=0) :
    pairing (md δ (part q Z)) (md θ (part p Y)) = 0 := by
  obtain ⟨f⟩ := complex_model
  have g := congrArg (fun x : F => x.coeff (q+p)) (critical_symmetry
    ((transport f _ _).mp c) (differentiate 0 δ) (differentiate 0 θ))
  have u : datum (0 : M) = 0 := map_zero (HahnSeries.C : ℂ →+* F).mapMatrix
  rw [differentiate_input,differentiate_input,diag_fixed r,diag_fixed t,u,zero_add,zero_add,
    Ray.first_pair (low_diff _ _ j) (low_diff _ _ v),add_comm q p,
    Ray.first_pair (low_diff _ _ v) (low_diff _ _ j),Ray.first_diff,Ray.first_diff,
    Ray.first_diff,Ray.first_diff,z,pairing,pairing,transpose_zero,Matrix.zero_mul,trace_zero] at g
  exact g

def Varies (d : I → ℂ) (X E : M) :=
  ∀ A ∈ speeds d X, ∃ θ : Derv, (∀ i, θ (d i)=0) ∧ md θ E=A

theorem invariant (a : AlgebraicIndependent ℚ d) (c : critical (diagonal d) X)
    (b : critical (BoundaryRoute.input d Y) Z) (v : low p Y) (j : low q Z)
    (l : AlgBridge.Sector d (part q Z)) (k : Varies d X (part p Y))
    (r : ∀ i, δ (d i)=0) (x : md δ X=0) (z : md δ (part p Y)=0) :
    md δ (part q Z)=0 := by
  have m (A : M) (u : A ∈ speeds d X) : pairing (md δ (part q Z)) A=0 := by
    obtain ⟨θ,t,rfl⟩ := k A u
    exact annihilates b v j r z θ t
  apply fixed_of_orthogonal a l δ r
  intro L s
  obtain ⟨A,u,n⟩ := no_base a c s
  refine ⟨A,n,m A u,?_⟩
  have g := congrArg δ (m A u)
  rwa [md_pairing,m _ (stable c r x u),add_zero,map_zero] at g

#print axioms stable
#print axioms invariant

end SP03.Series.PoleVariation
end
