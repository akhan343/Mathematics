module
public import SP03.JetTraceQuotient

/-! Exact solution of the two symmetric-block equations in the singular chart. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix JetFrame
set_option maxHeartbeats 3500000

variable {K : Type} [Field K]
theorem tGap_sym {X : B K} (h : tGap X = 0) : Xᵀ = X := by
  have q : X 0 1 = X 1 0 := sub_eq_zero.mp h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q]

theorem scaled_sym (X : B K) (v : K) (h : tGap X=0) : (v • X)ᵀ=v • X := by
  rw [transpose_smul,tGap_sym h]

theorem reg_symmetric (P : M K) (s α β : K) (hd : (P 1 1).det≠0)
    (x : α * s * (P 1 1).trace = -tLeft P P) (y : β * (P 1 1).trace = -s*tRight P P) :
    let a := α • (k : B K)
    let S := (s • a - P 2 1) * (P 1 1)⁻¹
    let z := (P 1 1)⁻¹ * (β • k - s • P 1 2)
    RegSolve P S z a s := by
  dsimp only
  have u : tGap (k * (P 1 1).adjugate) = -(P 1 1).trace := by
    simp [tGap,k,adjugate_fin_two,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  have v : tGap ((P 1 1).adjugate * k) = -(P 1 1).trace := by
    simp [tGap,k,adjugate_fin_two,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  have gap_sub (A B₀ : B K) : tGap (A-B₀) = tGap A - tGap B₀ := by
    simp only [tGap,Matrix.sub_apply]; abel
  have gap_scale (c : K) (A : B K) : tGap (c • A) = c * tGap A := by
    simp [tGap,mul_sub]
  constructor
  · rw [Matrix.inv_def,Matrix.mul_smul]
    apply scaled_sym
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,gap_sub,gap_scale,gap_scale,u]
    unfold tLeft at x
    linear_combination -x
  · rw [Matrix.inv_def,Matrix.smul_mul]
    apply scaled_sym
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,gap_sub,gap_scale,gap_scale,v]
    unfold tRight at y
    linear_combination -y
  · rw [transpose_smul,k_tr,smul_neg]
  · rw [Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),Matrix.mul_one]
    abel
  · rw [← Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mul,
      add_sub_cancel,transpose_smul,k_tr,smul_neg]

def tSolvedS (X : M F) (α : F) :=
  (parameter • (α • k) - X 2 1) * (X 1 1)⁻¹
def tSolvedZ (X : M F) (β : F) := (X 1 1)⁻¹ * (β • k - parameter • X 1 2)

theorem regular_equations (P T V W Y : M ℂ)
    (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace=0) (ht' : (T 1 1).trace≠0)
    (h : tLeft P P=0) (h' : tLeft P T + tLeft T P=0) :
    let X := tSweep P T V W Y
    let α := alphaSeries P T V W Y
    let β := betaSeries P T V W Y
    RegSolve X (tSolvedS X α) (tSolvedZ X β) (α • k) parameter := by
  obtain ⟨p,t,_⟩ := steps P T V W Y
  have n := (t 1 1).trace.over.ne ht'
  have z : (putM P 1 1).trace=0 := by
    change (putB (P 1 1)).trace=0
    have k := congrArg DiagPole.cst ht
    rw [trace_fin_two,map_add,map_zero] at k
    rw [trace_fin_two]
    exact k
  have e : (tSweep P T V W Y 1 1).trace = parameter * (tStep₁ T V W Y 1 1).trace := by
    rw [sweep_eq,Matrix.add_apply,Matrix.smul_apply,trace_add,z,zero_add,trace_smul,smul_eq_mul]
  have l : tLeft (putM P) (putM P) = 0 := by rw [tLeft_const,h,map_zero]
  have m : tLeft (putM P) (putM T) + tLeft (putM T) (putM P)=0 := by
    rw [tLeft_const,tLeft_const,← map_add,h',map_zero]
  apply reg_symmetric _ _ _ _ ((p 1 1).diff.over.det.ne hd)
  · rw [e,alphaSeries,sweep_eq,tStep₁,tLeft_fact _ _ _ _ l m]
    unfold tStep₁ at n
    field_simp
  rw [e,betaSeries]
  field_simp

#print axioms regular_equations

end SP03.Series.JetFrame
end
