module
public import SP03.JetFrameDet
public import SP03.JetFrameLyap

/-! Exact Laurent arcs at unmarked angles away from the three exceptional
compressions. These are special arcs, and each angle may have its own data. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3500000
variable {d : Idx 4 → ℂ} {x y z : ℂ}

theorem det_shift (A : B ℂ) : (1+A).det = 1 + A.trace + A.det := by
  simp [det_fin_two,Matrix.trace,Fin.sum_univ_two]
  ring

theorem compression_regular {X Y : B ℂ}
    (a : X.det ≠ 0) (b : Y.det ≠ 0) (c : (X+Y).det-X.det-Y.det ≠ 0) :
    (Complex.I • (X⁻¹ * Y)).det ≠ 0 ∧ (Complex.I • (X⁻¹ * Y)).trace ≠ 0 := by
  have q : X * (X⁻¹ * Y)=Y := Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr a)
  have det : (X⁻¹ * Y).det ≠ 0 := by
    intro k
    apply b
    rw [← q,det_mul,k,mul_zero]
  have t : (X⁻¹ * Y).trace ≠ 0 := by
    intro k
    apply c
    have r : X + Y = X * (1+X⁻¹*Y) := by rw [Matrix.mul_add,Matrix.mul_one,q]
    have b' := congrArg Matrix.det q
    rw [det_mul] at b'
    rw [r,det_mul,det_shift,k,← b']
    ring
  rw [det_smul,trace_smul,smul_eq_mul]
  exact ⟨mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) det,mul_ne_zero Complex.I_ne_zero t⟩

theorem dual_columns (a : AlgebraicIndependent ℚ d) (h : x ≠ 0) (c : x^2+y^2+z^2=0) :
    Dual (aD d) (bD d) (columnsN d x y z) (columnsV d x y z) := by
  refine ⟨diagonal_transpose _,diagonal_transpose _,?_,?_,?_,?_⟩
  · rw [aD,bD,diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  · rw [columnsN,← delta,normalized_pair a,normal_null h c]
  · rw [columnsN,columnsV,← delta,normalized_pair a,normal_unit h c]
  rw [columnsV,← delta,normalized_pair a,normal_dual h c]

theorem principal (a : AlgebraicIndependent ℚ d) (h : x ≠ 0) (c : x^2+y^2+z^2=0)
    (S : B ℂ) :
    let n := columnsN d x y z
    let v := columnsV d x y z
    stack (adapted (aD d) (bD d) n v S) * DiagPole.lead ℂ *
      (stack (right (aD d) (bD d) n v))ᵀ = AlgBridge.family d Complex.I 1 x y z := by
  dsimp only
  rw [stack_lead]
  apply blade_lead (n:=columnsN d x y z) a
  have i : (AlgBridge.invB d)ᵀ=AlgBridge.invB d := diagonal_transpose _
  have t : (AlgBridge.undoMat d)ᵀ=AlgBridge.undoMat d := diagonal_transpose _
  rw [columnsN,normalizeDelta,transpose_mul,transpose_mul,i,t,AlgBridge.pull,← normal_blade h c]
  simp only [Matrix.mul_assoc]

theorem conic_realizes (a : AlgebraicIndependent ℚ d) (h : x ≠ 0) (c : x^2+y^2+z^2=0)
    (f : evaluate (DiagPhase.data d).f x y ≠ 0)
    (q : evaluate (DiagPhase.data d).q x y ≠ 0)
    (m : evaluate (DiagPhase.data d).m x y ≠ 0) :
    DiagPole.Realizes d (AlgBridge.family d Complex.I 1 x y z) := by
  let n := columnsN d x y z
  let X := Fmat (aD d) (bD d) n
  let Y := Tmat (aD d) (bD d) n
  have b : X.det ≠ 0 := (det_F a h c).trans_ne f
  have v : Y.det ≠ 0 := (det_T a h c).trans_ne q
  have w : (X+Y).det-X.det-Y.det ≠ 0 := (det_mixed a h c).trans_ne m
  have s : X⁻¹ * X = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr b)
  have l := dual_columns a h c
  have t := l.frame s
  have u := l.shape s
  have k := coords_eq t (DiagPole.double (aD d) (bD d))
  have e : DiagPole.double (aD d) (bD d) = diagonal d := (AlgBridge.diag_data d).symm
  rw [e] at k u
  rw [← principal a h c X⁻¹]
  apply realizes_shape t u
  · rw [← e,center]
    exact (compression_regular b v w).1
  · rw [← e,center]
    exact (compression_regular b v w).2
  exact k

#print axioms conic_realizes

end SP03.Series.JetFrame
end
