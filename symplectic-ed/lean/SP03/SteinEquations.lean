module
public import SP03.SteinDefect

/-! Two Stein equations and a residual equation in the normalized chart. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

def variableC (A : Sq m) := (4:ℂ) • A - 1
def lead (C : Sq m) := (4:ℂ)⁻¹ • (C+1)
theorem lead_var (A : Sq m) : lead (variableC A) = A := by
  rw [lead,variableC,sub_add_cancel,smul_smul,inv_mul_cancel₀ (by norm_num),one_smul]
theorem var_lead (C : Sq m) : variableC (lead C)=C := by
  rw [variableC,lead,smul_smul,mul_inv_cancel₀ (by norm_num),one_smul,add_sub_cancel_right]
theorem var_trans (A : Sq m) : variableC Aᵀ=(variableC A)ᵀ := by
  rw [variableC,variableC,transpose_sub,transpose_smul,transpose_one]
theorem four (A : Sq m) : (4:ℂ) • A = A+A+(A+A) := by
  rw [show (4:ℂ)=2+2 by norm_num,add_smul,two_smul]

def action (C T : Sq m) := C*T*Cᵀ-T
def rhs (C c : Sq m) := (C+1)*c+cᵀ*(C+1)ᵀ
def balance (A T c : Sq m) := Aᵀ*(T*variableC A-c) - (T+cᵀ)*A
def value (A S T b c : Sq m) :=
  T*variableC A*S - c*S - T*b + A⁻¹ᵀ*A⁻¹ᵀ
variable {A B K F S T b c d : Sq m}

theorem balance_equation :
    balance A T c=0 ↔ action (variableC A)ᵀ T=rhs (variableC A)ᵀ c := by
  have t : action (variableC A)ᵀ T - rhs (variableC A)ᵀ c=(4:ℂ) • balance A T c := by
    rw [action,rhs,transpose_transpose,transpose_add,transpose_transpose,transpose_one,
      balance,variableC,transpose_sub,transpose_smul,transpose_one,sub_add_cancel,sub_add_cancel,
      Matrix.smul_mul,Matrix.mul_smul,← smul_add]
    simp only [four]
    noncomm_ring
  conv_rhs => rw [← sub_eq_zero]
  rw [t,smul_eq_zero]
  simp

theorem blocks_sub (a b c d A B K F : Sq m) :
    fromBlocks a b c d - fromBlocks A B K F=fromBlocks (a-A) (b-B) (c-K) (d-F) := by
  simp only [sub_eq_add_neg,fromBlocks_neg,fromBlocks_add]

theorem corner :
    (defect (unitData b c d - fromBlocks A B K F) (fromBlocks A B K F)).toBlocks₁₁ =
    ((1-A)ᵀ*K+(c-K)ᵀ*A)+((1-A)ᵀ*K+(c-K)ᵀ*A)ᵀ := by
  simp only [defect,test,unitData,Q,D,signH,halves,blocks_sub,fromBlocks_multiply,
    fromBlocks_transpose,fromBlocks_add,Matrix.mul_zero,Matrix.mul_one,
    add_zero,zero_add,toBlocks_fromBlocks₁₁]
  rw [add_comm ((c-K)ᵀ*A)]

theorem diagonal (t : Tᵀ=T) :
    (defect (unitData b c d - fromBlocks A B (T*A) F) (fromBlocks A B (T*A) F)).toBlocks₁₁ =
      -balance A T c := by
  rw [corner,balance,variableC,four]
  simp only [transpose_mul,transpose_add,transpose_sub,transpose_one,transpose_transpose,t]
  noncomm_ring

theorem opposite (s : Sᵀ=S) :
    (defect (unitData b c d - chart A S T)ᵀ (chart A S T)ᵀ).toBlocks₁₁ =
      -balance Aᵀ S bᵀ := by
  rw [transpose_sub,chart,unitData,fromBlocks_transpose,fromBlocks_transpose,transpose_one,
    transpose_mul A S,s]
  exact diagonal s

theorem off_corner :
    (defect (unitData b c d - fromBlocks A B K F) (fromBlocks A B K F)).toBlocks₁₂ =
      Aᵀ*d+Kᵀ*b-cᵀ*B-F := by
  simp only [defect,test,unitData,Q,D,signH,halves,blocks_sub,fromBlocks_multiply,
    fromBlocks_transpose,fromBlocks_add,Matrix.mul_zero,Matrix.mul_one,
    add_zero,zero_add,toBlocks_fromBlocks₁₂,transpose_mul,transpose_add,transpose_sub,
    transpose_one,transpose_transpose]
  noncomm_ring

theorem off_equation (h : IsUnit A.det) (t : Tᵀ=T) (z : balance A T c=0) :
    (defect (unitData b c d - chart A S T) (chart A S T)).toBlocks₁₂=0 ↔ value A S T b c=d := by
  rw [balance,sub_eq_zero] at z
  have e : (defect (unitData b c d - chart A S T) (chart A S T)).toBlocks₁₂ =
      Aᵀ*(d-value A S T b c) := by
    rw [chart,off_corner,transpose_mul,t,value,Matrix.mul_sub,Matrix.mul_add,
      ← Matrix.mul_assoc _ A⁻¹ᵀ,mul_it h,Matrix.one_mul,Matrix.mul_sub,
      ← Matrix.sub_mul,← Matrix.mul_assoc Aᵀ,z]
    noncomm_ring
  rw [e]
  constructor
  · intro g
    have p := congrArg (A⁻¹ᵀ * ·) g
    rw [← Matrix.mul_assoc,it_mul h,Matrix.one_mul,Matrix.mul_zero,sub_eq_zero] at p
    exact p.symm
  · intro g
    rw [g,sub_self,Matrix.mul_zero]

theorem chart_critical (h : IsUnit A.det) (s : Sᵀ=S) (t : Tᵀ=T) :
    Critical (unitData b c d) (chart A S T) ↔
    action (variableC A) S=rhs (variableC A) bᵀ ∧
    action (variableC A)ᵀ T=rhs (variableC A)ᵀ c ∧ value A S T b c=d := by
  have g := chart_sp h s t
  have e : (defect (unitData b c d-chart A S T) (chart A S T)).toBlocks₁₁ =
      -balance A T c := diagonal t
  rw [Critical,and_iff_right g,defect_iff g h,e,opposite s,neg_eq_zero,neg_eq_zero]
  have o : balance Aᵀ S bᵀ=0 ↔ action (variableC A) S=rhs (variableC A) bᵀ := by
    rw [balance_equation,var_trans,transpose_transpose]
  rw [← o,← balance_equation]
  exact ⟨fun ⟨a,w,p⟩ => ⟨w,a,(off_equation h t a).1 p⟩,
    fun ⟨w,a,p⟩ => ⟨a,w,(off_equation h t a).2 p⟩⟩
end SP03.Stein
