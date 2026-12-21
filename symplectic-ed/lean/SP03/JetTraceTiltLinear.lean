module
public import SP03.JetTraceTilt
public import SP03.JetTraceAffine

/-! Affine dependence of the normalized tilt on the second shell displacement. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

variable {K : Type} [Field K]

theorem tLeft_scale (P V : M K) (r : K) : tLeft P (r • V) = r * tLeft P V := by
  simp [tLeft,tGap,adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem tLeft_scale_left (P V : M K) (r : K) : tLeft (r • V) P = r * tLeft V P := by
  simp [tLeft,tGap,mul_sub]

theorem tA_scale (P T V : M K) (r : K) : tA P T (r • V) - tA P T 0 = r • (tA P T V - tA P T 0) := by
  simp only [tA,tAlpha,tLeft_scale,tLeft_scale_left,tLeft_zero,tLeft_zero_left,← sub_smul,smul_smul]
  congr 1
  ring

theorem tS'_scale (P T V : M K) (r : K) :
    tS' P T (r • V) - tS' P T 0 = r • (tS' P T V - tS' P T 0) := by
  simp only [tS',← Matrix.sub_mul,sub_sub_sub_cancel_right,tA_scale,Matrix.smul_mul]

theorem tZ'_scale (P T V : M K) (r : K) :
    tZ' P T (r • V) - tZ' P T 0 = r • (tZ' P T V - tZ' P T 0) := by
  have b : tBeta' P T (r • V) - tBeta' P T 0 = r * (tBeta' P T V - tBeta' P T 0) := by
    simp only [tBeta',Matrix.smul_apply,trace_smul,smul_eq_mul,Matrix.zero_apply,trace_zero]
    ring
  simp only [tZ',← Matrix.mul_sub,sub_sub_sub_cancel_right,← sub_smul,b,← smul_smul,Matrix.mul_smul]

theorem traceK_add_smul (P : M K) (q : B K) (V T : M K) (x : K) :
    traceK P q (V + x • T) = traceK P q V + x • traceN P q T := by
  simp only [traceN,traceK,tA_add,tS'_add,tZ'_add,tA_scale,tS'_scale,tZ'_scale]
  generalize spinDir P q = R
  generalize tS P = S, tZ P R = z, tA P R V = a, tA P R T = a₁, tA P R 0 = a₀
  generalize tS' P R V = g, tS' P R T = g₁, tS' P R 0 = g₀
  generalize tZ' P R V = b, tZ' P R T = b₁, tZ' P R 0 = b₀
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [slopeTilt,regO,halfNeg,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
      smul_add,smul_sub,smul_smul,mul_comm _ x] <;> abel

end SP03.Series.JetFrame
end
