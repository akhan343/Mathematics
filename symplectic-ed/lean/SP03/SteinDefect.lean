module
public import SP03.SteinChart

/-! Opposite tangent equations recover the missing block of the normal equations. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

def defect (W X : ComplexMat m) := test W X + (test W X)ᵀ
variable {W X : ComplexMat m}

theorem defect_symm : (defect W X)ᵀ=defect W X := by
  rw [defect,transpose_add,transpose_transpose,add_comm]

theorem test_opposite (g : Sp X) (W : ComplexMat m) :
    D m*X*Q m * test W X * (D m*X*Q m)ᵀ= -(test Wᵀ Xᵀ)ᵀ := by
  have j : std m ℂ * D m = -Q m := by rw [← JQ,← Matrix.mul_assoc,std_square,neg_one_mul]
  have k : Q m * X * D m * (D m*X*Q m)ᵀ = -1 := by
    rw [transpose_mul,transpose_mul,Qt,Dt,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (D m),DQ,Matrix.mul_assoc _ X,Matrix.mul_assoc _ (X*_),
      sp_reverse g,Matrix.mul_assoc,j,mul_neg,QQ]
  simp only [test,transpose_mul,transpose_transpose,Qt,Dt,Matrix.mul_assoc] at k ⊢
  rw [k,mul_neg_one,mul_neg,mul_neg,mul_neg]

theorem defect_opposite (g : Sp X) (W : ComplexMat m) :
    D m*X*Q m * defect W X * (D m*X*Q m)ᵀ= -defect Wᵀ Xᵀ := by
  have t := congrArg Matrix.transpose (test_opposite g W)
  rw [transpose_mul,transpose_transpose,transpose_mul (D m*X*Q m) (test W X),transpose_neg,transpose_transpose,
    ← Matrix.mul_assoc] at t
  rw [defect,Matrix.mul_add,Matrix.add_mul,t,test_opposite g,defect,neg_add_rev]

theorem opposite_corner (g : Sp X) (e : (defect W X).toBlocks₁₁=0)
    (f : (defect W X).toBlocks₁₂=0) :
    X.toBlocks₁₁ * (defect W X).toBlocks₂₂ * X.toBlocks₁₁ᵀ=
    -(defect Wᵀ Xᵀ).toBlocks₁₁ := by
  have z : (defect W X).toBlocks₂₁=0 := by
    rw [← defect_symm]
    exact (show (defect W X).toBlocks₁₂ᵀ=0 by rw [f,transpose_zero])
  have b := fromBlocks_toBlocks (defect W X)
  rw [e,f,z] at b
  have h := defect_opposite g W
  rw [← b] at h
  have t := congrArg (fun M : ComplexMat m => M.toBlocks₁₁) h
  generalize (defect W X).toBlocks₂₂=Y at t
  generalize (defect Wᵀ Xᵀ)=V at t ⊢
  rw [← fromBlocks_toBlocks X] at t
  simp [Q,D,signH,halves,fromBlocks_transpose,fromBlocks_multiply] at t
  exact t

theorem defect_iff (g : Sp X) (h : IsUnit X.toBlocks₁₁.det) :
    skew (test W X) ↔ (defect W X).toBlocks₁₁=0 ∧
      (defect Wᵀ Xᵀ).toBlocks₁₁=0 ∧ (defect W X).toBlocks₁₂=0 := by
  rw [skew,eq_neg_iff_add_eq_zero,add_comm,← defect]
  constructor
  · intro e
    have q := defect_opposite g W
    rw [e,Matrix.mul_zero,Matrix.zero_mul,eq_comm,neg_eq_zero] at q
    rw [e,q]
    exact ⟨rfl,rfl,rfl⟩
  rintro ⟨a,b,c⟩
  have z : (defect W X).toBlocks₂₁=0 := by
    rw [← defect_symm]
    exact (show (defect W X).toBlocks₁₂ᵀ=0 by rw [c,transpose_zero])
  have v := opposite_corner g a c
  rw [b,neg_zero] at v
  have q := congrArg (fun M => X.toBlocks₁₁⁻¹*M*X.toBlocks₁₁⁻¹ᵀ) v
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,nonsing_inv_mul _ h,
    Matrix.one_mul,Matrix.mul_assoc,mul_it h,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul] at q
  have t := fromBlocks_toBlocks (defect W X)
  rw [a,c,z,q,fromBlocks_zero] at t
  exact t.symm
end SP03.Stein
