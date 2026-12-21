module
public import SP03.FlowArcEnds

/-! Two polynomial symplectic motions for one rank-one direction. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.PolynomialArc
open Matrix Gauge.Plane.Pole AlgBridge DiagonalLoss Triple.Census Triple.FourSplit
set_option maxHeartbeats 2500000

variable {A H : M}
def rankOne (x : Vec 4) (c : ℂ) : M := c • (vecMulVec x x * J)

theorem shear (x : Vec 4) (c : ℂ) (A : M) :
    (1 + rankOne x c)*A = slide A x c := by
  rw [Matrix.add_mul,Matrix.one_mul,rankOne,Matrix.smul_mul,Matrix.mul_assoc,vecMulVec_mul]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul,slide,of_apply,
    Pi.add_apply,Pi.smul_apply,col_apply]
  have h : (x ᵥ* (J * A)) j = SP03.form x (A.col j) := by
    rw [vecMul,SP03.form]
    rfl
  rw [h]
  ring

theorem nil_lie (x : Vec 4) (c : ℂ) :
    lie (rankOne x c) ∧ rankOne x c * rankOne x c = 0 := by
  constructor
  · simp only [rankOne,lie,transpose_smul,transpose_mul,transpose_vecMulVec,
      J,std_transpose,Matrix.smul_mul,Matrix.mul_smul,Matrix.neg_mul,Matrix.mul_assoc,
      smul_neg,neg_add_cancel]
  · have z : (x ᵥ* J) ⬝ᵥ x = 0 := by
      rw [← dotProduct_mulVec]; exact form_self _
    rw [rankOne,Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,vecMulVec_mul,
      vecMulVec_mul_vecMulVec,z]
    simp

theorem unipotent {K : Type} [Field K] {B : Mat 4 K}
    (b : lie B) (n : B*B=0) (s : K) : Sp (1+s • B) := by
  have l := eq_neg_of_add_eq_zero_left b
  rw [Sp,transpose_add,transpose_one,transpose_smul,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,
    l,smul_neg,Matrix.add_mul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.neg_mul,
    Matrix.smul_mul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_assoc,n,
    Matrix.mul_zero,smul_zero,add_zero]
  abel

theorem on_formal (x : Vec 4) (c : ℂ) (s : F) :
    Sp (1+s • datum (rankOne x c)) := by
  obtain ⟨h,n⟩ := nil_lie x c
  have z : datum (0 : M) = 0 := map_zero (HahnSeries.C : ℂ →+* F).mapMatrix
  apply unipotent _ _ s
  · rw [lie,std_const,show (datum (rankOne x c))ᵀ = datum (rankOne x c)ᵀ from rfl,
      ← put_mul,← put_mul,← put_plus,h,z]
  rw [← put_mul,n,z]

theorem sqstep (H : M) : Jet (parameter^2 • datum H) 0 0 := by
  have z : datum (0 : M) = 0 := map_zero (HahnSeries.C : ℂ →+* F).mapMatrix
  have h : parameter^2 • datum H = mono 2 H := by
    ext i j : 1
    change HahnSeries.single (1:ℚ) (1:ℂ) ^ 2 * HahnSeries.single 0 (H i j) = _
    rw [sq,HahnSeries.single_mul_single,HahnSeries.single_mul_single,one_mul,
      one_mul,add_zero,one_add_one_eq_two]
    rfl
  rw [Jet,h,step_eq,z,scalar_zero,add_zero,sub_zero]
  exact mono_low _ _

theorem square_motion (x : Vec 4) (c : ℂ) :
    ∃ P : HF, Sp P ∧ Jet P 1 0 ∧ Ends 2 P (1+rankOne x c) := by
  refine ⟨_,on_formal x c (parameter^2),?_,(Ends.id.widen (by decide)).add (Ends.second _)⟩
  simpa only [put_id,add_zero] using (Jet.const 1).add (sqstep (rankOne x c))

theorem loop_motion (x : Vec 4) (c : ℂ) :
    ∃ P : HF, Sp P ∧ Jet P 1 (rankOne x c) ∧ Ends 2 P 1 := by
  let H := rankOne x c
  have v {K : Type} [Field K] (a b : K) (B : Mat 4 K) : (a-b) • B = a • B - b • B :=
    sub_smul a b B
  refine ⟨_,on_formal x c (parameter-parameter^2),?_,?_⟩
  · rw [v,← add_sub_assoc,← step_eq]
    simpa only [put_id,sub_zero] using (Jet.linear 1 H).sub (sqstep H)
  · rw [v]
    have t := (Ends.id.widen (show 0 ≤ 2 by decide)).add ((Ends.first H).sub (Ends.second H))
    simpa only [sub_self,add_zero] using t

end SP03.Series.DiagPhase.PolynomialArc
end
