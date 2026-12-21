module
public import SP03.JetFrameTraceTest
public import SP03.JetFrameMarkDelta

/-! Third-order corner identities. The purely angular chart change
has zero obstruction. The correction paired with the polar term has a
symmetric lower left corner. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame.TraceFlow
open Matrix
set_option maxHeartbeats 3500000
variable {P T Y : M ℂ} {q : B ℂ}

theorem zero_input (s : Shape P) (hq : P 2 1*q = 1) (hR : P 2 2 = 0) :
    stretch q (E P q) = 0 ∧ right q (E P q) = 0 ∧
    Z₀ P q = adj P q (E P q) ∧ adj P q (E P q) 2 2 = 0 := by
  obtain ⟨a,b,c,d⟩ := E_blocks s hq hR
  have y : stretch q (E P q) = 0 := by simp [stretch,ang,b,c]
  have z : right q (E P q) = 0 := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [right,ang,b,spinB]
  have w : markC (stretch q (E P q)) = 0 := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [markC,y]
  refine ⟨y,z,by rw [Z₀,w,Matrix.zero_mul,add_zero],?_⟩
  rw [adj,z,w,Matrix.mul_zero,Matrix.zero_mul,sub_zero,sub_zero]
  simp only [Matrix.sub_apply,Matrix.neg_apply,Matrix.mul_apply]
  simp [left,spinA,Fin.sum_univ_succ,d,s.row,hR]

theorem offset_blocks (s : Shape P) (hq : P 2 1*q = 1) (hR : P 2 2 = 0) :
    offset P q 3 0 = 0 ∧ offset P q 2 0 = 0 ∧ offset P q 3 2 = 0 := by
  obtain ⟨_,z,w,d⟩ := zero_input s hq hR
  have v := spinDir_free s hq hR
  have t := adj_free s hq hR (E_blocks s hq hR).1
  have j := spinDir_mid s hR q
  simp only [offset,extra3,z,w,Matrix.mul_zero,add_zero,Matrix.smul_apply,
    Matrix.add_apply,Matrix.mul_apply]
  simp [spinLeft,spinA,spinB,left,Fin.sum_univ_succ,d,t.col,t.row,v.col,v.row,j]

theorem lift_blocks (s : Shape P) (hR : P 2 2 = 0) (q : B ℂ) (Y : M ℂ) :
    lift P q Y 3 0 = 0 ∧ lift P q Y 2 0 = -(P 2 1 * ang q Y) ∧
      lift P q Y 3 2 = (ang q Y)ᵀ := by
  have l : lift P q Y = -(left P q Y * P) - P * right q Y := by
    unfold lift adj
    abel
  rw [l]
  simp only [Matrix.sub_apply,Matrix.neg_apply,Matrix.mul_apply]
  simp [left,right,spinA,spinB,Fin.sum_univ_succ,s.row,s.col,hR]

theorem drift_corner (s : Shape P) (hq : P 2 1*q = 1) (hR : P 2 2 = 0) :
    (drift P q 3 0)ᵀ = drift P q 3 0 := by
  have v := spinDir_free s hq hR
  have qh := mul_eq_one_comm.mp hq
  have p (X : B ℂ) : q * (P 2 1 * X) = X := by rw [← Matrix.mul_assoc,qh,Matrix.one_mul]
  obtain ⟨a,b,c⟩ := lift_blocks s hR q (traceL P q)
  simp only [drift,Matrix.smul_apply,Matrix.add_apply,Matrix.mul_apply]
  simp [spinLeft,spinA,spinB,left,right,Fin.sum_univ_succ,v.col,v.row,a,b,c,
    Matrix.mul_assoc,p,transpose_smul,k_tr]
  abel

end SP03.Series.JetFrame.TraceFlow
end
