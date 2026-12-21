module
public import SP03.SeriesVertex
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Both side constraints on the limit. The two tangent tests use
independent infinitesimal symplectic motions on the left and right. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {X : Mat m F} {U Z : ComplexMat m}

def side (U Z : ComplexMat m) :=
  Zᵀ * std m ℂ * Z = 0 ∧ ∀ H, lie H → pairing (U-Z) (Z*H) = 0

def central (U Z : ComplexMat m) := side U Z ∧ side Uᵀ Zᵀ

theorem side_at (l : low 0 (scale X)) (c : critical (rescaled U) X) :
    side U (limit X) := by
  have g {K : Type} [Field K] {B : Mat m K} (sp : Sp B) (s : K) :
      (s • B)ᵀ * std m K * (s • B) = s • (s • std m K) := by
    rw [transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      show Bᵀ * std m K * B = _ from sp]
  have e : (scale X)ᵀ * std m F * scale X = scale (scale (std m F)) := g c.1 _
  have t := congrArg (part 0) e
  rw [right_part (l.tr.right jlow) l,right_part l.tr jlow,part_transpose,jpart,
    jlow.scaled.drops] at t
  refine ⟨t,?_⟩
  have st := stationary nonzero (U:=datum U) c
  have k : skew ((scale X - datum U)ᵀ * scale X * std m F) := by
    apply trace_test.mp
    intro W w
    rw [Matrix.mul_assoc _ (std m F) W,Matrix.mul_assoc]
    exact st _ (lie_iff.mpr ⟨W,w,rfl⟩)
  have y := congrArg (part 0) k
  have r := (l.sub (datum_low U)).tr
  have neg (A : Mat m F) : part 0 (-A) = -part 0 A := by ext i j; rfl
  rw [neg,part_transpose,right_part (r.right l) jlow,right_part r l,jpart,part_transpose,
    part_sub,part_data] at y
  intro H h
  obtain ⟨B,sy,rfl⟩ := lie_iff.mp h
  have w : skew ((limit X-U)ᵀ * limit X * std m ℂ) := y
  have v := trace_test.mpr w B sy
  rw [pairing,← neg_sub,transpose_neg,neg_mul,trace_neg,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,v,neg_zero]

theorem transpose_branch {K : Type} [Field K] [CharZero K] {A B : Mat m K}
    (c : critical A B) : critical Aᵀ Bᵀ := by
  obtain ⟨s,K,⟨k,e⟩,_⟩ := normal_iff.mp c
  rw [polynomial_system]
  refine ⟨by rw [Sp,transpose_transpose,sp_reverse s],?_⟩
  rw [skew,residual,← transpose_sub,transpose_transpose,e,add_sub_cancel_left]
  simp only [transpose_mul,transpose_transpose,std_transpose,show Kᵀ = _ from k,
    mul_neg,neg_mul,neg_neg,Matrix.mul_assoc]

theorem central_at (a : AlgebraicIndependent ℚ (flat U)) (c : critical (rescaled U) X) :
    central U (limit X) :=
  ⟨side_at (integral_scale a c) c,side_at (X:=Xᵀ) (U:=Uᵀ) (integral_scale a c).tr (transpose_branch c)⟩

theorem rank_bound (w : central U Z) : Z.rank ≤ m := by
  have j : IsUnit (std m ℂ).det := by
    rw [std,det_neg]; exact (isUnit_one.neg.pow _).mul (Matrix.isUnit_det_J _ _)
  have e := rank_mul_ge (Zᵀ * std m ℂ) Z
  rw [rank_mul_eq_left_of_isUnit_det _ _ j,rank_transpose,w.1.1,rank_zero] at e
  simp only [Idx,Fintype.card_sum,Fintype.card_fin] at e
  omega

theorem rank_zero_iff : Z.rank = 0 ↔ Z = 0 := by
  constructor
  · intro h
    rw [← finrank_range_mulVecLin,Submodule.finrank_eq_zero,LinearMap.range_eq_bot] at h
    ext i j
    have d : Z *ᵥ Pi.single j 1 = 0 := DFunLike.congr_fun h _
    rw [Matrix.mulVec_single_one] at d
    exact congrFun d i
  · rintro rfl
    exact Matrix.rank_zero
end SP03.Series
end
