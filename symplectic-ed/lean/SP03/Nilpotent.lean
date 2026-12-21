module
public import SP03.LinearSimple

/-! On the split locus the symplectically self-adjoint centralizer of
the Gram operator contains no nonzero square-zero matrix. -/
@[expose] public section
noncomputable section
namespace SP03.Pencil
open Matrix
variable {m : ℕ} {U A : ComplexMat m}

theorem split_unit (s : Split U) : IsUnit U.det := by
  obtain ⟨R,d,⟨_,nz⟩,_,g⟩ := s
  have j : IsUnit (std m ℂ).det := by
    rw [std,det_neg]; exact (isUnit_one.neg.pow _).mul (Matrix.isUnit_det_J _ _)
  have r : IsUnit (gram (U*R)).det := by
    rw [g,jd,det_mul,paired_diag,det_diagonal]
    exact j.mul (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => nz _))
  rw [gram,det_mul,det_mul U] at r
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right r)

theorem nil_zero (s : Split U)
    (self : Aᵀ * std m ℂ = std m ℂ * A)
    (com : A * (-(std m ℂ * gram U)) = -(std m ℂ * gram U) * A)
    (nil : A * A = 0) : A = 0 := by
  obtain ⟨R,d,⟨inj,_⟩,sp,g⟩ := s
  let T := -(std m ℂ * Rᵀ * std m ℂ)
  have tr : T * R = 1 := by
    rw [show T = _ from rfl,neg_mul,Matrix.mul_assoc,Matrix.mul_assoc,
      ← Matrix.mul_assoc Rᵀ,show Rᵀ * std m ℂ * R = _ from sp,std_square,neg_neg]
  have rt := mul_eq_one_comm.mp tr
  let B := T*A*R
  have jt : std m ℂ * T = Rᵀ * std m ℂ := by simp [T,← Matrix.mul_assoc]
  have tj : Tᵀ * std m ℂ = std m ℂ * R := by
    simpa using congrArg Matrix.transpose jt
  have sb : Bᵀ * std m ℂ = std m ℂ * B := by
    unfold B
    rw [transpose_mul,transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,tj,
      ← Matrix.mul_assoc Aᵀ,self,← Matrix.mul_assoc,← Matrix.mul_assoc,← jt]
    simp only [Matrix.mul_assoc]
  have p : T * (-(std m ℂ * gram U)) * R = paired d := by
    have eq : Rᵀ * gram U * R = jd d := by simpa [gram,Matrix.mul_assoc] using g
    have e : T * std m ℂ = std m ℂ * Rᵀ := by simp [T,Matrix.mul_assoc]
    rw [mul_neg,neg_mul,← Matrix.mul_assoc T,e,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Rᵀ,
       eq,jd,← Matrix.mul_assoc,std_square,neg_mul,one_mul,neg_neg]
  have cb : B * paired d = paired d * B := by
    unfold B
    rw [← p]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc R T,rt,one_mul,
      ← Matrix.mul_assoc A (-(std m ℂ * gram U)),com]
  obtain ⟨w,b⟩ := self_central d inj B sb cb
  have z : B * B = 0 := by
    simp only [B,Matrix.mul_assoc,← Matrix.mul_assoc R T,rt,one_mul,
      ← Matrix.mul_assoc A A,nil,zero_mul,mul_zero]
  rw [b,paired_diag,diagonal_mul_diagonal] at z
  have wz (i) : w (halfIdx i) = 0 :=
    mul_self_eq_zero.mp (by simpa using congrArg (fun M : ComplexMat m => M i i) z)
  have bz : B = 0 := by rw [b,paired_diag]; simp only [wz,diagonal_zero]
  have f := congrArg (fun M => R*M*T) bz
  simpa only [B,Matrix.mul_assoc,← Matrix.mul_assoc R T,rt,one_mul,mul_one,mul_zero,zero_mul] using f

theorem no_leading {Y : ComplexMat m} (s : Split U)
    (h : std m ℂ * (Uᵀ * Y * std m ℂ) = 0) : Y = 0 := by
  have e := congrArg (fun M => std m ℂ * M * std m ℂ) h
  have z : Uᵀ * Y = 0 := by
    simpa only [← Matrix.mul_assoc,std_square,neg_mul,one_mul,Matrix.mul_assoc (Uᵀ * Y),
      mul_neg,mul_one,neg_neg,mul_zero,zero_mul] using e
  have a : IsUnit Uᵀ.det := by rw [det_transpose]; exact split_unit s
  simpa [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ a] using congrArg (fun M => Uᵀ⁻¹ * M) z

end SP03.Pencil
end
