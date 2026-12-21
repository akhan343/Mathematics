module
public import SP03.JetFrameSpinBlocks
public import SP03.JetFrameCurveLinear

/-! Separation of the radial obstruction from the affine angular functional. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3400000
variable {P T : M ℂ} {q a b c d f u v : B ℂ}

def skewGap (Y : M ℂ) := Y 3 0 0 1 - Y 3 0 1 0

theorem skewGap_zero (Y : M ℂ) : skewGap Y = 0 ↔ (Y 3 0)ᵀ = Y 3 0 := by
  rw [skewGap,sub_eq_zero]
  constructor
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;> simp [t]
  exact fun h => congrArg (fun A : B ℂ => A 1 0) h

theorem force_f (s : Shape P) (hq : P 2 1 * q = 1) (hR : P 2 2 = 0) (t : FreeBlocks T)
    (z : T + (canonical P).linear + actC v * anchor + actA a b c d * P + P * spinB f u = 0) :
    f = -(q * (canonical P).linear 2 0) := by
  have x := congrArg (q * ·) (first_blocks s hR t z).1
  rwa [← Matrix.mul_assoc,mul_eq_one_comm.mp hq,Matrix.one_mul,Matrix.mul_neg] at x

theorem twist_sym (f : B ℂ) (hu : uᵀ = -u) :
    (twistHalf u f - u*f)ᵀ = twistHalf u f - u*f := by
  rw [twistHalf,transpose_sub,transpose_smul,transpose_add,transpose_mul,transpose_mul,
    transpose_transpose,hu,Matrix.mul_neg,Matrix.neg_mul,smul_add,smul_add,smul_neg,smul_neg]
  module

theorem spinAccel_gap (s : Shape P) (hq : P 2 1 * q = 1) (hR : P 2 2 = 0)
    (t : FreeBlocks T) (hu : uᵀ = -u)
    (z : T + (canonical P).linear + actC v * anchor + actA a b c d * P + P * spinB f u = 0) :
    skewGap (spinAccel P T (actA a b c d) (spinB f u) (actC v)) = spinSkew P q := by
  have y := (first_blocks s hR t z).2.1
  have l := force_f s hq hR t z
  have e := congrArg (fun m : B ℂ => m 1 0) (twist_sym f hu)
  simp only [Matrix.transpose_apply,Matrix.sub_apply] at e
  have w : (canonical P).linear 3 1*f = -((canonical P).linear 3 1*q*(canonical P).linear 2 0) := by
    rw [l,Matrix.mul_neg,Matrix.mul_assoc]
  rw [skewGap,(spinAccel_blocks s hR T a b c d f u v).1,y,Matrix.sub_mul,w]
  simp only [spinSkew,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply]
  linear_combination e

def spinVar (P : M ℂ) (q : B ℂ) (T : M ℂ) :=
  let H := linearDeriv P T
  (H 3 2 + q * (H 2 0 - T 2 1 * q * (canonical P).linear 2 0)).trace

def spinConst (P : M ℂ) (q f v : B ℂ) :=
  let L := (canonical P).linear
  (-(1/2:ℂ) • (v*P 0 2) - L 3 3*fᵀ +
    q * (L 2 1*f - P 2 3*((canonical P).quadratic 3 0 + L 3 1*f))).trace

theorem spinAccel_trace (s : Shape P) (hq : P 2 1 * q = 1) (hR : P 2 2 = 0) (t : FreeBlocks T)
    (z : T + (canonical P).linear + actC v * anchor + actA a b c d * P + P * spinB f u = 0) :
    spinTrace P q (spinAccel P T (actA a b c d) (spinB f u) (actC v)) =
      spinVar P q T + spinConst P q f v := by
  obtain ⟨_,y,m,n⟩ := first_blocks s hR t z
  obtain ⟨r,w,l⟩ := spinAccel_blocks s hR T a b c d f u v
  have e : T 2 1 * q * (canonical P).linear 2 0 = -(T 2 1*f) := by
    rw [force_f s hq hR t z,Matrix.mul_neg,neg_neg,Matrix.mul_assoc]
  have g : dᵀ*P 2 1 = T 2 1 + (canonical P).linear 2 1 - P 2 3*u := eq_sub_of_add_eq n
  rw [spinTrace,w,l,r,m,y,g]
  dsimp only [spinVar,spinConst]
  rw [e,← trace_add,neg_smul]
  congr 1
  simp only [Matrix.mul_assoc,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_neg]
  abel

theorem spinVar_angle (P : M ℂ) (q : B ℂ) (T : M ℂ) (θ : ℂ) :
    spinVar P q (T + θ • spinDir P q) = spinVar P q T + θ * spinSlope P q := by
  simp only [spinVar,spinSlope,linearDeriv_add_smul,Matrix.add_apply,Matrix.smul_apply,
    Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,
    trace_add,trace_sub,trace_smul,smul_eq_mul]
  ring

#print axioms spinAccel_gap
#print axioms spinAccel_trace
end SP03.Series.JetFrame
end
