module
public import SP03.JetFrameLeft

/-! Explicit adapted frames when the first compression is invertible. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix DiagPole
set_option maxHeartbeats 3300000

def compress (a b : Four) (n : Tall) (P : Four) := nᵀ * (b*b-a*a) * (P*n)
def Fmat (a b : Four) (n : Tall) := compress a b n (a*b)
def Tmat (a b : Four) (n : Tall) := compress a b n (a*a+b*b)
def mid (a b : Four) (n : Tall) : Tall := (-1/2:ℂ) • (a*b*n)
def third (a b : Four) (n : Tall) (S : B ℂ) : Tall :=
  ((-e) • (S*(nᵀ*(b*b-a*a))))ᵀ
def fourth (a b : Four) (n v : Tall) (S : B ℂ) : Tall :=
  ((e/2) • (vᵀ*(b*b-a*a) - vᵀ*(b*b-a*a)*(a*b*n)*(S*(nᵀ*(b*b-a*a)))))ᵀ
def adapted (a b : Four) (n v : Tall) (S : B ℂ) : Cols :=
  left n (mid a b n) (third a b n S) (fourth a b n v S)

variable {a b : Four} {n v : Tall} {S : B ℂ}

theorem Dual.complement (u : Dual a b n v) (f : S * Fmat a b n = 1) :
    Complement n (mid a b n) (third a b n S) (fourth a b n v S) := by
  change S * (nᵀ * (b*b-a*a) * (a*b*n)) = 1 at f
  constructor
  · rw [third,transpose_transpose,Matrix.smul_mul,Matrix.mul_assoc,u.nn,Matrix.mul_zero,smul_zero]
  · rw [third,mid,transpose_transpose,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,
      f,smul_smul,show -e * (-1/2:ℂ) = e/2 by ring]
    rfl
  · rw [fourth,transpose_transpose,Matrix.smul_mul,Matrix.sub_mul,u.vn,Matrix.mul_assoc _ _ n,
      Matrix.mul_assoc S,u.nn,Matrix.mul_zero,Matrix.mul_zero,sub_zero]
    rfl
  rw [fourth,mid,transpose_transpose,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,
    Matrix.mul_assoc (vᵀ*(b*b-a*a)*(a*b*n)) _ (a*b*n),Matrix.mul_assoc S,f,Matrix.mul_one,sub_self,smul_zero,smul_zero]

theorem Dual.frame (u : Dual a b n v) (f : S*Fmat a b n=1) :
    DiagPole.Frame (stack (adapted a b n v S)) (stack (right a b n v)) e :=
  build_frame (u.complement f).alt u.alt u.metric (left_eigen _ _ _ _)

theorem Dual.column (u : Dual a b n v) :
    double a b * r a b n = -(plus (mid a b n) + plus (mid a b n)) := by
  have h : mid a b n + mid a b n= -(a*b*n) := by
    rw [mid,← add_smul,show (-1/2:ℂ)+(-1/2)= -1 by ring,neg_one_smul]
  rw [double,r,fromBlocks_mul_fromRows,Matrix.zero_mul,Matrix.zero_mul,zero_add,add_zero,
    Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,u.ab]
  ext i j
  cases i with
  | inl i =>
    change (b*a*n) i j = -(mid a b n i j + mid a b n i j)
    rw [← Matrix.add_apply,h,u.ab,Matrix.neg_apply,neg_neg]
  | inr i =>
    change (e • (b*a*n)) i j = -((e • mid a b n) i j + (e • mid a b n) i j)
    rw [← Matrix.add_apply,← smul_add,h,u.ab,smul_neg,Matrix.neg_apply,neg_neg]

theorem Dual.row (u : Dual a b n v) :
    (plus n)ᵀ * std 4 ℂ * double a b = (r a b n)ᵀ * std 4 ℂ := by
  rw [plus,r,std_blocks,double,transpose_fromRows,transpose_fromRows,
    fromCols_mul_fromBlocks,fromCols_mul_fromBlocks,fromCols_mul_fromBlocks]
  simp [transpose_smul,transpose_mul,u.sa,u.sb]

theorem Dual.shape (u : Dual a b n v) (f : S * Fmat a b n = 1) :
    Shape (coords (adapted a b n v S) (right a b n v) (double a b)) :=
  coords_shape (u.complement f).alt u.alt u.column u.row

theorem center (a b : Four) (n v : Tall) (S : B ℂ) :
    coords (adapted a b n v S) (right a b n v) (double a b) 1 1 =
      e • (S * Tmat a b n) := by
  rw [coords_center]
  change -((minus (third a b n S))ᵀ * std 4 ℂ * double a b * w a b n) = _
  have k (c : Tall) : (minus c)ᵀ * std 4 ℂ * double a b * w a b n =
      cᵀ * ((a*a+b*b)*n) := by
    rw [minus,w,std_blocks,double,transpose_fromRows,fromCols_mul_fromBlocks,
      fromCols_mul_fromBlocks,fromCols_mul_fromRows]
    simp [transpose_smul,Matrix.mul_assoc,Matrix.add_mul,Matrix.mul_add,smul_smul,e,
      Complex.I_mul_I]
  rw [k,third,transpose_transpose,Matrix.smul_mul,neg_smul,neg_neg,Matrix.mul_assoc]
  rfl

end SP03.Series.JetFrame
end
