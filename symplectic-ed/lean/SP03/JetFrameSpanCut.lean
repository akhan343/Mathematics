module
public import SP03.JetFrameSpanSolve

/-! A linear solve modulo the nine unrestricted blocks of the frame. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2500000

variable {L R : ComplexMat 4}

theorem join_surj (V : ComplexMat 4) : ∃ Y, join Y = V := by
  refine ⟨of (fun i l => !![V (.inl i) (.inl l), V (.inl i) (.inr l);
    V (.inr i) (.inl l), V (.inr i) (.inr l)]), ?_⟩
  ext i l
  rcases i with i|i <;> rcases l with l|l <;> rfl

theorem data_surj (f : DiagPole.Frame L R DiagPole.e) (V : ComplexMat 4) :
    ∃ Y, data L R Y = V := by
  obtain ⟨Y,w⟩ := join_surj (DiagPole.back L * V * R)
  refine ⟨Y,?_⟩
  rw [data,w,← Matrix.mul_assoc,← Matrix.mul_assoc,DiagPole.back_right f.left,
    Matrix.one_mul,Matrix.mul_assoc,DiagPole.back_right f.right,Matrix.mul_one]

theorem span_trace (Y : M ℂ) :
    (join (tr Plan.lead * j * h * Y)).trace = Y 3 0 0 1 - Y 3 0 1 0 := by
  have t : tr (Plan.lead : M ℂ) * j * h =
      !![0,0,0,k;0,0,0,0;0,0,0,0;0,0,0,0] := by
    ext i l : 1
    simp only [Matrix.mul_apply]
    fin_cases i <;> fin_cases l <;> simp [tr,Plan.lead,k_tr,Fin.sum_univ_succ,j,h]
  rw [t]
  simp [Matrix.trace,Idx,Fintype.sum_sum_type,join,place,lane,Fin.sum_univ_succ,Matrix.mul_apply,k,sub_eq_add_neg,Matrix.sum_apply]
  ring

theorem span_Hsq : DiagPole.H DiagPole.e * DiagPole.H DiagPole.e = -1 := by
  have t : (h : M ℂ) * h = 1 := by
    ext i l : 1
    fin_cases i <;> fin_cases l <;> simp [h,Matrix.mul_apply,Fin.sum_univ_succ]
  have j1 : join (1 : M ℂ) = 1 := by
    ext i l
    rcases i with i|i <;> rcases l with l|l <;> by_cases z : i=l <;> simp [join,place,lane,Matrix.one_apply,z]
  rw [← join_h,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,DiagPole.e2,
    ← join_mul,t,j1,neg_one_smul]

theorem span_gram (f : DiagPole.Frame L R DiagPole.e) :
    Lᵀ * L = -DiagPole.e • join (j*h) := by
  have y := f.left
  rw [Matrix.mul_assoc,f.eig,← Matrix.mul_assoc] at y
  have v := congrArg (fun A => A * DiagPole.H DiagPole.e) y
  rw [Matrix.mul_assoc,span_Hsq,Matrix.mul_neg,Matrix.mul_one,← join_h,
    ← join_j,Matrix.mul_smul,← join_mul] at v
  rw [neg_smul,← v,neg_neg]

theorem pairing_iff (f : DiagPole.Frame L R DiagPole.e) (Y : M ℂ) :
    pairing (L * DiagPole.lead ℂ * Rᵀ) (data L R Y) = 0 ↔ (Y 3 0)ᵀ = Y 3 0 := by
  have i : DiagPole.e ≠ 0 := Complex.I_ne_zero
  rw [pairing,data,transpose_mul,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm R]
  simp only [Matrix.mul_assoc]
  rw [DiagPole.back_left f.right,Matrix.mul_one,← Matrix.mul_assoc Lᵀ,span_gram f,
    Matrix.smul_mul,Matrix.mul_smul,← join_lead,← join_tr,← join_mul,← join_mul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,trace_smul,span_trace,smul_eq_mul,mul_eq_zero,
    neg_eq_zero,or_iff_right i,sub_eq_zero]
  constructor
  · intro t
    ext a b
    fin_cases a <;> fin_cases b <;> simp [t]
  exact fun z => congrArg (fun A : B ℂ => A 1 0) z

end SP03.Series.JetFrame
end
