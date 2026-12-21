module
public import SP03.JetFrameMark

/-! An explicit first-order cancellation with the unique angle that
annuls the second angular obstruction. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000
variable {P : M ℂ} {q : B ℂ}

theorem markV_sym
    (ht : ((canonical P).linear 3 2 + q * (canonical P).linear 2 0).trace = 0) :
    (markV P q)ᵀ = markV P q := by
  apply skew_axis
  rw [markF,trace_add,trace_transpose,trace_neg,trace_neg,← neg_add,← trace_add,ht,neg_zero]

theorem markBase_free (s : Shape P) (hq : P 2 1 * q = 1) (hR : P 2 2 = 0) :
    FreeBlocks (markBase P q) := by
  have qh := mul_eq_one_comm.mp hq
  let L := (canonical P).linear
  have x : L 0 0 = 0 := rfl
  have y : L 3 0 = 0 := rfl
  have z : P 2 1 * markF P q = -L 2 0 := by
    rw [markF,Matrix.mul_neg,← Matrix.mul_assoc,hq,Matrix.one_mul]
  constructor
  · intro i
    simp only [markBase,markLeft,Matrix.sub_apply,Matrix.neg_apply,Matrix.mul_apply]
    fin_cases i <;>
      simp [spinA,spinB,markW,markC,Fin.sum_univ_succ,s.row,s.col,hR,Matrix.mul_add,
        show (canonical P).linear = L from rfl,z,x,y] <;> module
  intro i
  simp only [markBase,markLeft,Matrix.sub_apply,Matrix.neg_apply,Matrix.mul_apply]
  fin_cases i <;>
    simp [spinA,spinB,markW,markC,Fin.sum_univ_succ,s.row,s.col,hR,
      markV,Matrix.mul_assoc,qh,k_square,show (canonical P).linear = L from rfl,y]
  abel

theorem markLeft_repr (P : M ℂ) (q : B ℂ) :
    ∃ a b c d, actA a b c d = markLeft P q := by
  unfold markLeft
  dsimp only
  exact ⟨_,_,_,_,rfl⟩

theorem markFirst_eq (P : M ℂ) (q : B ℂ) (θ : ℂ) :
    markBase P q + θ • spinDir P q + (canonical P).linear +
      actC (markV P q) * anchor + (markLeft P q + θ • spinLeft P q) * P +
        P * spinB (markF P q) (θ • k) = 0 := by
  have z : spinB (markF P q) 0 = actB (markF P q) 0 := by
    simpa using spinB_shift (markF P q) 0
  rw [markBase,spinB_shift,z,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
    spinDir,smul_sub,smul_neg,show markC (markV P q)=actC (markV P q) from rfl,
    show (markW : M ℂ)=anchor from rfl]
  abel

theorem markAngle_eq (s : Shape P) (hq : P 2 1 * q = 1) (hR : P 2 2 = 0) :
    markAngle P q = -(spinVar P q (markBase P q) + spinConst P q (markF P q) (markV P q)) /
      spinSlope P q := by
  obtain ⟨a,b,c,d,e⟩ := markLeft_repr P q
  have h := markFirst_eq P q 0
  rw [zero_smul,add_zero,zero_smul,add_zero,zero_smul,← e] at h
  have z := spinAccel_trace s hq hR (markBase_free s hq hR) h
  rw [← z,e]
  rfl

end SP03.Series.JetFrame
end
