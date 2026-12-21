module
public import SP03.JetTraceDefs
public import SP03.JetFrameSpin

/-! Symmetry of the left Lyapunov datum through the first displacement of the conic. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

variable {P : M ℂ} {q : B ℂ}

theorem gap_symmetric {X : B ℂ} (h : Xᵀ=X) : tGap X=0 :=
  sub_eq_zero.mpr (congrArg (fun A : B ℂ => A 1 0) h)

theorem adj_gap {X : B ℂ} (s : Xᵀ=X) (A : B ℂ) :
    tGap (X*A.adjugate) = -tGap (X*A) := by
  have v : X 0 1 = X 1 0 := congrArg (fun B => B 1 0) s
  simp [Matrix.mul_apply,tGap,adjugate_fin_two,Fin.sum_univ_two,v]
  ring

theorem spin_column (P : M ℂ) (q : B ℂ) :
    let c := (-(k*q))ᵀ
    let d := (2:ℂ)⁻¹ • (P 1 2 * k)
    spinDir P q 1 1 = -(c * P 0 1 + d * P 1 1) + P 1 3*k ∧
      spinDir P q 2 1 = dᵀ * P 2 1 + ((2:ℂ)⁻¹ • (P 0 2*k))ᵀ * P 3 1 + P 2 3*k := by
  dsimp only
  simp only [spinDir,Matrix.sub_apply,Matrix.neg_apply,Matrix.mul_apply]
  simp [spinLeft,spinA,spinB,Fin.sum_univ_succ]
  abel

theorem trace_left (s : Shape P) (hq : P 2 1 * q = 1) (sym : (P 2 1)ᵀ=P 2 1)
    (e : (P 1 1)ᵀ * P 2 1 = P 2 1 * P 1 1)
    (b : (P 0 1)ᵀ = P 2 1 * (P 1 3 - (1/2:ℂ) • (P 1 1 * P 1 2)))
    (r : P 2 3 = (1/2:ℂ) • (P 2 1 * P 1 2)) :
    tLeft P P = 0 ∧ tLeft P (spinDir P q) + tLeft (spinDir P q) P=0 := by
  let c := (-(k*q))ᵀ
  let d := (2:ℂ)⁻¹ • (P 1 2 * k)
  have x : P 2 1 * c = k := by
    rw [show c=(-(k*q))ᵀ from rfl,transpose_neg,transpose_mul,k_tr,Matrix.mul_neg qᵀ,
      neg_neg,← Matrix.mul_assoc,← sym,← transpose_mul,mul_eq_one_comm.mp hq,
      transpose_one,Matrix.one_mul]
  have y : P 2 1 * d = P 2 3*k := by
    unfold d
    rw [Matrix.mul_smul,← Matrix.mul_assoc,r,Matrix.smul_mul,one_div]
  have p : dᵀ * P 2 1 = -(k*(P 2 3)ᵀ) := by
    rw [← sym,← transpose_mul,y,transpose_mul,k_tr,Matrix.neg_mul]
  have a : P 0 1 = (P 2 1 * P 1 3)ᵀ - (P 2 3)ᵀ * P 1 1 := by
    have j : P 0 1 = (P 2 1 * P 1 3 - (P 1 1)ᵀ * P 2 3)ᵀ := by
      rw [← transpose_transpose (P 0 1),b,r,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,
        ← Matrix.mul_assoc (P 1 1)ᵀ,e,Matrix.mul_assoc]
    rw [j,transpose_sub,transpose_mul (P 1 1)ᵀ (P 2 3),transpose_transpose]
  have t : spinDir P q 2 1 = -(k*(P 2 3)ᵀ) + P 2 3*k := by
    obtain ⟨_,u⟩ := spin_column P q
    rw [u,show P 3 1=0 from s.row 1,Matrix.mul_zero,add_zero]
    rw [p]
  have l : (spinDir P q 2 1)ᵀ=spinDir P q 2 1 := by
    rw [t,transpose_add,transpose_neg,transpose_mul,transpose_mul,k_tr,transpose_transpose,
      Matrix.mul_neg,Matrix.neg_mul,neg_neg,add_comm]
  have m : P 2 1 * spinDir P q 1 1 + spinDir P q 2 1 * P 1 1 =
      -(k*(P 2 1 * P 1 3)ᵀ) + (P 2 1 * P 1 3)*k := by
    rw [(spin_column P q).1,t,a,Matrix.mul_add,Matrix.mul_neg,Matrix.mul_add,
      ← Matrix.mul_assoc (P 2 1) c,← Matrix.mul_assoc (P 2 1) d,x,y,
      ← Matrix.mul_assoc (P 2 1) (P 1 3)]
    noncomm_ring
  constructor
  · rw [tLeft,adj_gap sym,neg_eq_zero]
    apply gap_symmetric
    rw [transpose_mul,sym,e]
  rw [tLeft,tLeft,adj_gap sym,adj_gap l,← neg_add,neg_eq_zero]
  have z : (P 2 1 * spinDir P q 1 1 + spinDir P q 2 1 * P 1 1)ᵀ =
      P 2 1 * spinDir P q 1 1 + spinDir P q 2 1 * P 1 1 := by
    rw [m]
    generalize P 2 1 * P 1 3 = Y
    rw [transpose_add,transpose_neg,transpose_mul,transpose_mul,k_tr,transpose_transpose,
      Matrix.mul_neg,Matrix.neg_mul,neg_neg,add_comm]
  have j := gap_symmetric z
  simp only [tGap,Matrix.add_apply] at j ⊢
  linear_combination j

#print axioms trace_left

end SP03.Series.JetFrame
end
