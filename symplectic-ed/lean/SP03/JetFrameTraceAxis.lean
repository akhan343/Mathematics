module
public import SP03.JetFrameTraceBase

/-! The angular obstruction at order two vanishes identically at a
trace contact. This computation uses the actual diagonal lift relations. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame.TraceFlow
open Matrix
set_option maxHeartbeats 3400000
variable {P : M ℂ} {q : B ℂ}

theorem inv_axis {m : B ℂ} (h : m.trace = 0) :
    m⁻¹ = -(m.det⁻¹) • m := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv,adjugate_fin_two,neg_smul,← smul_neg]
  congr 1
  rw [trace_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eq_neg_of_add_eq_zero_left h]

theorem axis_times (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace = 0)
    (e : (P 1 1)ᵀ * P 2 1 = P 2 1 * P 1 1) (T : M ℂ) :
    let μ := tBeta P T * (P 1 1).det⁻¹
    k * tZ P T = (-μ) • (P 1 1)ᵀ ∧
      k * tZ P T * tS P = μ • P 2 1 ∧ tS P * tZ P T = μ • (P 2 1 * k) := by
  let μ := tBeta P T * (P 1 1).det⁻¹
  have i := Matrix.mul_nonsing_inv (P 1 1) (isUnit_iff_ne_zero.mpr hd)
  have z : tZ P T = (-μ) • (P 1 1*k) := by
    rw [tZ,inv_axis ht,Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_neg]
  have x : k * tZ P T = (-μ) • (P 1 1)ᵀ := by
    have w := skew_axis (P 1 1) ht
    have r := congrArg (k * ·) w
    rw [transpose_mul,k_tr,Matrix.neg_mul,Matrix.mul_neg,k_left,neg_neg] at r
    rw [z,Matrix.mul_smul,← r]
  refine ⟨x,?_,?_⟩
  · rw [x,tS,Matrix.smul_mul,← Matrix.mul_assoc,Matrix.mul_neg,e,Matrix.neg_mul,
      Matrix.mul_assoc,i,Matrix.mul_one,smul_neg,neg_smul,neg_neg]
  rw [z,tS,Matrix.mul_smul,Matrix.mul_assoc,← Matrix.mul_assoc _ (P 1 1),
    mul_eq_one_comm.mp i,Matrix.one_mul,Matrix.neg_mul,smul_neg,neg_smul,neg_neg]

theorem axis_cancel (hq : P 2 1*q = 1) (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace = 0)
    (e : (P 1 1)ᵀ * P 2 1 = P 2 1 * P 1 1)
    (b : (P 0 1)ᵀ = P 2 1 * (P 1 3 - (1/2:ℂ) • (P 1 1 * P 1 2)))
    (r : P 2 3 = (1/2:ℂ) • (P 2 1 * P 1 2)) (T : M ℂ) :
    let z := tZ P T
    let S := tS P
    let U := -(k*P 0 1)
    let R := -(z+z) - z*(P 2 3+S*P 1 3)
    (k*Rᵀ + q * (S*z*Uᵀ)).trace = 0 := by
  let μ := tBeta P T * (P 1 1).det⁻¹
  obtain ⟨x,y,w⟩ := axis_times hd ht e T
  have t (R : B ℂ) : (k*Rᵀ).trace = -(k*R).trace := by
    rw [← trace_transpose (k*Rᵀ),transpose_mul,transpose_transpose,k_tr,Matrix.mul_neg,
      trace_neg,trace_mul_comm]
  have a : (P 1 1)ᵀ * P 2 3 = (1/2:ℂ) • (P 2 1 * (P 1 1 * P 1 2)) := by
    rw [r,Matrix.mul_smul,← Matrix.mul_assoc,e,Matrix.mul_assoc]
  have l : (P 0 1).trace = (P 2 1 * P 1 3).trace - ((P 1 1)ᵀ * P 2 3).trace := by
    rw [← trace_transpose (P 0 1),b,Matrix.mul_sub,Matrix.mul_smul,trace_sub,a]
  dsimp only
  rw [trace_add,t,Matrix.mul_sub,Matrix.mul_neg,Matrix.mul_add,
    Matrix.mul_add,Matrix.mul_add,← Matrix.mul_assoc k _ (P 2 3),
    ← Matrix.mul_assoc k _ (tS P * _),← Matrix.mul_assoc _ (tS P),y,x,w,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    ← Matrix.mul_assoc q,← Matrix.mul_assoc q,mul_eq_one_comm.mp hq,Matrix.one_mul,
    transpose_neg,transpose_mul,k_tr,Matrix.mul_neg (P 0 1)ᵀ,neg_neg]
  have c : (k*((P 0 1)ᵀ*k)).trace = -(P 0 1).trace := by
    rw [trace_mul_comm,Matrix.mul_assoc,k_square,Matrix.mul_neg,Matrix.mul_one,trace_neg,trace_transpose]
  simp only [trace_add,trace_neg,trace_sub,trace_smul,c,smul_eq_mul,trace_transpose,ht,l]
  ring

end SP03.Series.JetFrame.TraceFlow
end
