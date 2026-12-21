module
public import SP03.JetFrameSpin
public import SP03.JetFrameSpanSolve

/-! The second-order data term after the first-order velocity vanishes. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2800000

def spinAccel (P T A B C : M ℂ) : M ℂ :=
  linearDeriv P T + (canonical P).quadratic - (1/2:ℂ) • (C*P) -
    (1/2:ℂ) • (A*A*P) - A*P*B - (1/2:ℂ) • (P*B*B)

def spinTrace (P : M ℂ) (q : B ℂ) (E : M ℂ) :=
  (E 3 2 + q * (E 2 0 - P 2 3 * E 3 0)).trace

variable {P T : M ℂ} {q : B ℂ}

theorem spinDir_free (s : Shape P) (hq : P 2 1 * q = 1) (hR : P 2 2 = 0) :
    FreeBlocks (spinDir P q) := by
  have qh := mul_eq_one_comm.mp hq
  constructor
  · intro i
    simp only [spinDir,spinLeft,Matrix.sub_apply,Matrix.neg_apply,Matrix.mul_apply]
    fin_cases i <;> simp [spinA,spinB,Fin.sum_univ_succ,s.col,s.row,hR,Matrix.mul_add]
    all_goals rw [← smul_add,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0),sub_self]
  intro i
  simp only [spinDir,spinLeft,Matrix.sub_apply,Matrix.neg_apply,Matrix.mul_apply]
  fin_cases i <;> simp [spinA,spinB,Fin.sum_univ_succ,s.row,s.col,hR,Matrix.mul_assoc,qh]

end SP03.Series.JetFrame
end
