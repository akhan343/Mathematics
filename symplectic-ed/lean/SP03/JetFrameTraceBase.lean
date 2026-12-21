module
public import SP03.JetFrameMark
public import SP03.JetFourthActionFormula
public import SP03.JetTraceDefs

/-! Linear block corrections at a trace point, with explicit coefficients
for both the pure angular displacement and the regularized pole. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame.TraceFlow
open Matrix
set_option maxHeartbeats 3500000
variable {K : Type} [Field K]

def ang (q : B K) (Y : M K) := -(q*Y 2 0)
def stretch (q : B K) (Y : M K) := (-Y 3 2 + (ang q Y)ᵀ)*k
def left (P : M K) (q : B K) (Y : M K) : M K :=
  let f := ang q Y
  spinA (Y 3 3-Y 3 1*q*P 2 3)ᵀ ((2:K)⁻¹ • (Y 0 0 + P 0 1*f))
    (Y 3 1*q)ᵀ ((2:K)⁻¹ • (Y 1 0 + P 1 1*f))
def right (q : B K) (Y : M K) := spinB (ang q Y) 0
def adj (P : M K) (q : B K) (Y : M K) :=
  -Y - left P q Y * P - P * right q Y - markC (stretch q Y) * markW
def lift (P : M K) (q : B K) (Y : M K) := adj P q Y + Y + markC (stretch q Y) * markW
def tau (P : M K) (q : B K) (Y : M K) :=
  (Y 3 2 + q * (Y 2 0 - P 2 3 * Y 3 0)).trace
def E (P : M K) (q : B K) := extra2 (spinLeft P q) (spinB 0 k) (spinDir P q)

variable {P Y : M ℂ} {q : B ℂ}

theorem adj_free (s : Shape P) (hq : P 2 1*q = 1) (hR : P 2 2 = 0) (y : Y 3 0 = 0) :
    FreeBlocks (adj P q Y) := by
  have qh := mul_eq_one_comm.mp hq
  have z : P 2 1 * ang q Y = -Y 2 0 := by
    rw [ang,Matrix.mul_neg,← Matrix.mul_assoc,hq,Matrix.one_mul]
  constructor
  · intro i
    simp only [adj,left,right,Matrix.sub_apply,Matrix.neg_apply,Matrix.mul_apply]
    fin_cases i <;>
      simp [spinA,spinB,markW,markC,Fin.sum_univ_succ,s.row,s.col,hR,Matrix.mul_add,z,y] <;> module
  intro i
  simp only [adj,left,right,Matrix.sub_apply,Matrix.neg_apply,Matrix.mul_apply]
  fin_cases i <;>
    simp [spinA,spinB,markW,markC,Fin.sum_univ_succ,s.row,s.col,hR,
      stretch,Matrix.mul_assoc,qh,k_square,y]
  abel

theorem stretch_sym (y : Y 3 0 = 0) (z : tau P q Y = 0) :
    (stretch q Y)ᵀ = stretch q Y := by
  rw [tau,y,Matrix.mul_zero,sub_zero] at z
  apply skew_axis
  rw [ang,trace_add,trace_transpose,trace_neg,trace_neg,← neg_add,← trace_add,z,neg_zero]

theorem E_blocks (s : Shape P) (hq : P 2 1*q = 1) (hR : P 2 2 = 0) :
    E P q 3 0 = 0 ∧ E P q 2 0 = 0 ∧ E P q 3 2 = 0 ∧ E P q 2 2 = 0 := by
  have h := spinDir_free s hq hR
  have j : spinDir P q 2 2 = 0 := by
    simp only [spinDir,Matrix.sub_apply,Matrix.neg_apply,Matrix.mul_apply]
    simp [spinLeft,spinA,spinB,Fin.sum_univ_succ,s.row,hR]
  simp only [E,extra2,Matrix.smul_apply,Matrix.add_apply,Matrix.mul_apply]
  simp [spinLeft,spinA,spinB,h.row,h.col,j,Fin.sum_univ_succ]

theorem adj_eq (P : M ℂ) (q : B ℂ) (Y : M ℂ) :
    adj P q Y + Y + actC (stretch q Y) * anchor + left P q Y * P + P * right q Y = 0 := by
  rw [adj,show markC (stretch q Y)=actC (stretch q Y) from rfl,show (markW : M ℂ)=anchor from rfl]
  abel

end SP03.Series.JetFrame.TraceFlow
end
