module
public import SP03.JetFrameSpan

/-! A linear solve modulo the nine unrestricted blocks of the frame. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2500000

theorem span {D Y : M ℂ} {q : B ℂ} (s : Shape D) (hq : D 2 1 * q = 1)
    (hR : D 2 2 = 0) (hs : (Y 3 0)ᵀ = Y 3 0)
    (ht : (Y 3 2 + q * (Y 2 0 - D 2 3 * Y 3 0)).trace = 0) :
    ∃ (T : M ℂ) (a b c d f jj ss : B ℂ), FreeBlocks T ∧ jjᵀ = jj ∧ ssᵀ = ss ∧
      Y = T + actA a b c d * D + D * actB f jj + actC ss * anchor := by
  have qh := mul_eq_one_comm.mp hq
  let f := q * (Y 2 0 - D 2 3 * Y 3 0)
  let ss := (Y 3 2 + fᵀ) * k
  have sym : ssᵀ = ss := skew_axis _ (by rw [trace_add,trace_transpose,← trace_add];exact ht)
  let c := (-(Y 3 1 * q))ᵀ
  let a := (-Y 3 3 - cᵀ * D 2 3)ᵀ
  let b := halfNeg (Y 0 0 - (D 0 1 * f + D 0 3 * Y 3 0))
  let d := halfNeg (Y 1 0 - (D 1 1 * f + D 1 3 * Y 3 0))
  let T := Y - actA a b c d * D - D * actB f (Y 3 0) - actC ss * anchor
  refine ⟨T,a,b,c,d,f,Y 3 0,ss,?_,hs,sym,by unfold T; abel⟩
  have b2 : -b - b = Y 0 0 - (D 0 1 * f + D 0 3 * Y 3 0) := twice_half _
  have d2 : -d - d = Y 1 0 - (D 1 1 * f + D 1 3 * Y 3 0) := twice_half _
  constructor
  · intro i
    simp only [T,Matrix.sub_apply,Matrix.mul_apply]
    fin_cases i <;> simp [actA,actB,actC,anchor,Fin.sum_univ_succ,s.col,s.row]
    · rw [Matrix.mul_add,Matrix.mul_neg,Matrix.mul_one,sub_right_comm,← b2]; abel
    · rw [Matrix.mul_add,Matrix.mul_neg,Matrix.mul_one,sub_right_comm,← d2]; abel
    unfold f
    rw [← Matrix.mul_assoc,hq,Matrix.one_mul]
    abel
  intro i
  simp only [T,Matrix.sub_apply,Matrix.mul_apply]
  fin_cases i <;> simp [actA,actB,actC,anchor,Fin.sum_univ_succ,s.row,s.col,hR]
  · simp [c,Matrix.mul_assoc,qh]
  · simp [ss,Matrix.mul_assoc,k_square]
  simp [a]

end SP03.Series.JetFrame
end
