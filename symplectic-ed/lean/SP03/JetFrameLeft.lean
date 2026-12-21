module
public import SP03.JetFrameRight

/-! The opposite eigenspace columns of the adapted left frame. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix DiagPole
set_option maxHeartbeats 3500000

def plus (x : Tall) : Pair := fromRows x (e • x)
def minus (x : Tall) : Pair := fromRows x (-(e • x))

def left (n m c l : Tall) : Cols := ![plus n,plus m,minus c,minus l]

def halfI : B ℂ := (e/2) • (1 : B ℂ)

structure Complement (n m c l : Tall) : Prop where
  cn : cᵀ*n=0
  cm : cᵀ*m=halfI
  ln : lᵀ*n=halfI
  lm : lᵀ*m=0

variable {n m c l : Tall}

theorem std_plus (x : Tall) : std 4 ℂ * plus x = e • plus x := by
  rw [plus,std_blocks,fromBlocks_mul_fromRows]
  ext i j
  cases i <;> simp [e,← mul_assoc,Complex.I_mul_I]

theorem std_minus (x : Tall) : std 4 ℂ * minus x = (-e) • minus x := by
  rw [minus,std_blocks,fromBlocks_mul_fromRows]
  ext i j
  cases i <;> simp [e,← mul_assoc,Complex.I_mul_I]

theorem pp (x y : Tall) : (plus x)ᵀ * plus y=0 := by
  rw [plus,plus,transpose_fromRows,fromCols_mul_fromRows,transpose_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,e,Complex.I_mul_I,neg_one_smul,add_neg_cancel]

theorem mm (x y : Tall) : (minus x)ᵀ * minus y=0 := by
  rw [minus,minus,transpose_fromRows,fromCols_mul_fromRows,transpose_neg,Matrix.neg_mul,
    Matrix.mul_neg,neg_neg,← fromCols_mul_fromRows,← transpose_fromRows]
  exact pp x y

theorem mp (x y : Tall) : (minus x)ᵀ * plus y=xᵀ*y+xᵀ*y := by
  rw [minus,plus,transpose_fromRows,fromCols_mul_fromRows,transpose_neg,Matrix.neg_mul,
    transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,e,Complex.I_mul_I,neg_one_smul,
    neg_neg]

theorem pm (x y : Tall) : (plus x)ᵀ * minus y=(yᵀ*x+yᵀ*x)ᵀ := by
  rw [← mp,transpose_mul,transpose_transpose]

theorem half_twice : e • (halfI + halfI) = -(1 : B ℂ) := by
  rw [halfI,← add_smul,show e/2+e/2=e by ring,smul_smul,e,Complex.I_mul_I,neg_one_smul]

theorem Complement.alt (z : Complement n m c l) :
    gram (left n m c l) (left n m c l) = JetFrame.j := by
  have ht : halfIᵀ = halfI := by rw [halfI,transpose_smul,transpose_one]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [gram,pieces,left,JetFrame.j,std_plus,std_minus,pp,mm,mp,pm,z.cn,z.cm,
      z.ln,z.lm,ht,-smul_add,half_twice]

theorem left_eigen (n m c l : Tall) (i : Fin 4) :
    std 4 ℂ * left n m c l i = ![e,e,-e,-e] i • left n m c l i := by
  fin_cases i <;> simp [left,std_plus,std_minus]

end SP03.Series.JetFrame
end
