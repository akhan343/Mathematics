module
public import SP03.JetFrameColumns

/-! A right frame from an arbitrary pair of dual null two-planes. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix DiagPole
set_option maxHeartbeats 3000000

def r (a b : Four) (n : Tall) : Pair := fromRows (b*n) (e • (a*n))
def w (a b : Four) (n : Tall) : Pair := fromRows (-(e • (a*n))) (b*n)
def right (a b : Four) (n v : Tall) : Cols :=
  ![r a b n,w a b n,-r a b v,w a b v]

structure Dual (a b : Four) (n v : Tall) : Prop where
  sa : aᵀ=a
  sb : bᵀ=b
  ab : a*b=b*a
  nn : nᵀ*(b*b-a*a)*n=0
  nv : nᵀ*(b*b-a*a)*v=1
  vv : vᵀ*(b*b-a*a)*v=0

variable {a b : Four} {n v : Tall}

theorem Dual.vn (u : Dual a b n v) : vᵀ * (b*b-a*a) * n = 1 := by
  have q := congrArg Matrix.transpose u.nv
  rwa [transpose_mul,transpose_mul,transpose_transpose,transpose_sub,transpose_mul,
    transpose_mul,u.sa,u.sb,← Matrix.mul_assoc,transpose_one] at q

theorem std_r (a b : Four) (n : Tall) : std 4 ℂ * r a b n = -w a b n := by
  rw [r,w,std_blocks,fromBlocks_mul_fromRows]
  ext i j
  cases i <;> simp

theorem std_w (a b : Four) (n : Tall) : std 4 ℂ * w a b n = r a b n := by
  rw [r,w,std_blocks,fromBlocks_mul_fromRows]
  simp

theorem Dual.rr (u : Dual a b n v) (x y : Tall) :
    (r a b x)ᵀ * r a b y = xᵀ*(b*b-a*a)*y := by
  rw [r,r,transpose_fromRows,fromCols_mul_fromRows,Matrix.mul_sub,Matrix.sub_mul]
  simp only [transpose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
    e,Complex.I_mul_I,neg_one_smul,transpose_mul,u.sa,u.sb,Matrix.mul_assoc,sub_eq_add_neg]

theorem Dual.ww (u : Dual a b n v) (x y : Tall) :
    (w a b x)ᵀ * w a b y = xᵀ*(b*b-a*a)*y := by
  rw [w,w,transpose_fromRows,fromCols_mul_fromRows,transpose_neg,Matrix.neg_mul,Matrix.mul_neg,
    neg_neg,add_comm]
  rw [← u.rr,r,r,transpose_fromRows,fromCols_mul_fromRows]

theorem Dual.rw_zero (u : Dual a b n v) (x y : Tall) :
    (r a b x)ᵀ * w a b y = 0 := by
  rw [r,w,transpose_fromRows,fromCols_mul_fromRows,transpose_smul,transpose_mul,
    transpose_mul,u.sa,u.sb,Matrix.mul_neg,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc a b,u.ab,Matrix.mul_assoc,
    neg_add_cancel]

theorem Dual.wr_zero (u : Dual a b n v) (x y : Tall) :
    (w a b x)ᵀ * r a b y = 0 := by
  rw [← transpose_transpose (r a b y),← transpose_mul,u.rw_zero,transpose_zero]

theorem Dual.metric (u : Dual a b n v) :
    pieces (right a b n v) (right a b n v) = g := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [pieces,right,g,u.rr,u.ww,u.rw_zero,u.wr_zero,u.nn,u.nv,u.vn,u.vv]

theorem Dual.alt (u : Dual a b n v) :
    gram (right a b n v) (right a b n v) = JetFrame.j := by
  ext i l : 1
  fin_cases i <;> fin_cases l <;>
    simp [gram,pieces,right,JetFrame.j,std_r,std_w,u.rr,u.ww,u.rw_zero,u.wr_zero,
      u.nn,u.nv,u.vn,u.vv]

end SP03.Series.JetFrame
end
