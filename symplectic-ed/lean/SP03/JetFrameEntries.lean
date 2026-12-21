module
public import SP03.JetFrameConic

/-! Coordinate entries in the adapted frames. In particular blocks
(2,1) and (2,2) in zero-based indices are exactly −F/2 and zero. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix DiagPole
set_option maxHeartbeats 3000000
variable {a b : Four} {n v : Tall}

theorem D_r (ab : a*b=b*a) (x : Tall) : double a b * r a b x = plus (a*b*x) := by
  rw [double,r,fromBlocks_mul_fromRows,plus,Matrix.zero_mul,Matrix.zero_mul,zero_add,
    add_zero,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,ab]

theorem upper_r (ab : a*b=b*a) (c x : Tall) :
    (minus c)ᵀ * (std 4 ℂ * (double a b * r a b x)) =
      (2*e) • (cᵀ * (a*b*x)) := by
  rw [D_r ab,std_plus,Matrix.mul_smul,mp,← two_smul ℂ,smul_smul,mul_comm]

theorem lower_r (ab : a*b=b*a) (c x : Tall) :
    (plus c)ᵀ * (std 4 ℂ * (double a b * r a b x)) = 0 := by
  rw [D_r ab,std_plus,Matrix.mul_smul,pp,smul_zero]

theorem upper_w (a b : Four) (c x : Tall) :
    (minus c)ᵀ * (std 4 ℂ * (double a b * w a b x)) = cᵀ * ((a*a+b*b)*x) := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,minus,w,std_blocks,double,transpose_fromRows,
    fromCols_mul_fromBlocks,fromCols_mul_fromBlocks,fromCols_mul_fromRows]
  simp [transpose_smul,Matrix.mul_assoc,Matrix.add_mul,Matrix.mul_add,smul_smul,e,
    Complex.I_mul_I]

theorem lower_w (a b : Four) (c x : Tall) :
    (plus c)ᵀ * (std 4 ℂ * (double a b * w a b x)) = cᵀ * ((b*b-a*a)*x) := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,plus,w,std_blocks,double,transpose_fromRows,
    fromCols_mul_fromBlocks,fromCols_mul_fromBlocks,fromCols_mul_fromRows]
  simp [transpose_smul,Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_sub,smul_smul,e,
    Complex.I_mul_I]
  abel

theorem commute_delta (u : Dual a b n v) : (a*b)*(b*b-a*a)=(b*b-a*a)*(a*b) := by
  have A : a*b*a=a*(a*b) := by rw [Matrix.mul_assoc,← u.ab]
  have B : b*(a*b)=a*b*b := by rw [← Matrix.mul_assoc,← u.ab]
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc (a*b) b,← Matrix.mul_assoc (a*b) a,
    A,Matrix.mul_assoc b b,B,← Matrix.mul_assoc b (a*b),B,Matrix.mul_assoc a a,
    Matrix.mul_assoc a (a*b),A]

theorem mid_delta (u : Dual a b n v) (y : Tall) :
    (mid a b n)ᵀ * ((b*b-a*a)*y) = (-1/2:ℂ) • (nᵀ*(b*b-a*a)*(a*b*y)) := by
  rw [mid,transpose_smul,transpose_mul,transpose_mul,u.sa,u.sb,← u.ab,Matrix.smul_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc (a*b),commute_delta u,Matrix.mul_assoc,
    Matrix.mul_assoc,Matrix.mul_assoc]

theorem low_blocks (u : Dual a b n v) (S : B ℂ) :
    let D := coords (adapted a b n v S) (right a b n v) (double a b)
    D 2 1 = (-1/2:ℂ) • Fmat a b n ∧ D 2 2 = 0 ∧
      D 2 3 = (-1/2:ℂ) • (nᵀ*(b*b-a*a)*(a*b*v)) := by
  simp [coords,adapted,gram,pieces,left,right,Matrix.mul_apply,Fin.sum_univ_four,
    JetFrame.j,lower_w,lower_r u.ab,mid_delta u,Fmat,compress]

end SP03.Series.JetFrame
end
