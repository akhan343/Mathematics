module
public import SP03.SteinOperator
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! The excluded spectrum, without a diagonalizability hypothesis. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

def fixed (C : Sq m) : Submodule ℂ (Sq m) where
  carrier := {Y | C*Y*Cᵀ=Y}
  zero_mem' := by simp
  add_mem' {A B} h k := by
    change C*(A+B)*Cᵀ=A+B
    rw [Matrix.mul_add,Matrix.add_mul,show C*A*Cᵀ=A from h,show C*B*Cᵀ=B from k]
  smul_mem' z Y h := by
    change C*(z • Y)*Cᵀ=z • Y
    rw [Matrix.mul_smul,Matrix.smul_mul,show C*Y*Cᵀ=Y from h]

def shift (C : Sq m) : Module.End ℂ (fixed C) where
  toFun Y := ⟨C*Y.val,show C*(C*Y.val)*Cᵀ=C*Y.val from by
    rw [Matrix.mul_assoc C (C*Y.val),show C*Y.val*Cᵀ=Y.val from Y.property]⟩
  map_add' _ _ := Subtype.ext (Matrix.mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (Matrix.mul_smul _ _ _)

def Eigen (C : Sq m) (z : ℂ) := ∃ v : Fin m → ℂ, v ≠ 0 ∧ C *ᵥ v=z • v
def Resonant (C : Sq m) := ∃ z w : ℂ, Eigen C z ∧ Eigen C w ∧ z*w=1
variable {C Y : Sq m} {z w : ℂ}

theorem fixed_iff : Regular C ↔ ∀ B, C*B*Cᵀ=B → B=0 := by
  rw [regular_iff]
  constructor
  · intro h B e
    exact h (by simp [action,e])
  · intro h A B e
    rw [action,action] at e
    exact sub_eq_zero.mp (h (A-B) (by
      rw [Matrix.mul_sub,Matrix.sub_mul]
      linear_combination (norm:=abel) e))

theorem eigen_of_left (e : C*Y=z • Y) (h : Y ≠ 0) : Eigen C z := by
  obtain ⟨j,u⟩ : ∃ j, (fun i => Y i j) ≠ 0 := by
    by_contra! k
    exact h (Matrix.ext fun i j => congrFun (k j) i)
  exact ⟨_,u,funext fun i => congrArg (fun M => M i j) e⟩

theorem resonant_of_singular (h : ¬ Regular C) : Resonant C := by
  rw [fixed_iff] at h
  push Not at h
  obtain ⟨Y,t,y⟩ := h
  have : Nontrivial (fixed C) :=
    ⟨⟨⟨Y,t⟩,0,fun e => y (congrArg Subtype.val e)⟩⟩
  obtain ⟨z,k⟩ := (shift C).exists_eigenvalue
  obtain ⟨A,u⟩ := k.exists_hasEigenvector
  have v : A.val ≠ 0 := fun e => u.2 (Subtype.ext e)
  have p : C*A.val=z • A.val := congrArg Subtype.val u.apply_eq_smul
  have f : C*A.val*Cᵀ=A.val := A.property
  rw [p,Matrix.smul_mul] at f
  have n : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at f
    exact v f.symm
  have q := congrArg Matrix.transpose f
  rw [transpose_smul,transpose_mul,transpose_transpose,← eq_inv_smul_iff₀ n] at q
  exact ⟨z,z⁻¹,eigen_of_left p v,eigen_of_left q (by simpa using v),mul_inv_cancel₀ n⟩

theorem sym_outer_ne {u v : Fin m → ℂ} (a : u ≠ 0) (b : v ≠ 0) :
    vecMulVec u v + vecMulVec v u ≠ 0 := by
  intro h
  obtain ⟨i,s⟩ := Function.ne_iff.mp a
  have t := congrArg (fun M => M i i) h
  change u i*v i+v i*u i=0 at t
  rw [mul_comm (v i),add_self_eq_zero] at t
  have k := (mul_eq_zero.mp t).resolve_left s
  apply b
  funext j
  have l := congrArg (fun M => M i j) h
  change u i*v j+v i*u j=0 at l
  rw [k,zero_mul,add_zero] at l
  exact (mul_eq_zero.mp l).resolve_left s

theorem sym_fixed (h : Resonant C) : ∃ Y : Sq m, Yᵀ=Y ∧ C*Y*Cᵀ=Y ∧ Y ≠ 0 := by
  obtain ⟨z,w,⟨u,a,e⟩,⟨v,b,f⟩,j⟩ := h
  have t : C*vecMulVec u v*Cᵀ=vecMulVec u v := by
    rw [mul_vecMulVec,vecMulVec_mul,vecMul_transpose,e,f,smul_vecMulVec,vecMulVec_smul,
      smul_smul,j,one_smul]
  have s := congrArg Matrix.transpose t
  rw [transpose_mul,transpose_transpose,transpose_mul,transpose_vecMulVec,
    ← Matrix.mul_assoc] at s
  exact ⟨_,by rw [transpose_add,transpose_vecMulVec,transpose_vecMulVec,add_comm],
    by rw [Matrix.mul_add,Matrix.add_mul,t,s],sym_outer_ne a b⟩

theorem reciprocal_criterion : Regular C ↔ ¬ Resonant C := by
  refine ⟨fun r t => ?_,fun e => by_contra (fun h => e (resonant_of_singular h))⟩
  obtain ⟨Y,_,g,n⟩ := sym_fixed t
  exact n ((fixed_iff.mp r) Y g)

theorem symmetric_criterion : Regular C ↔ ∀ Y, Yᵀ=Y → action C Y=0 → Y=0 := by
  constructor
  · intro h Y _ e
    exact (regular_iff.mp h) (e.trans (by simp [action]))
  intro h
  rw [reciprocal_criterion]
  intro g
  obtain ⟨Y,s,t,n⟩ := sym_fixed g
  exact n (h Y s (by rw [action,t,sub_self]))

theorem plus_unit (h : Regular C) : IsUnit (C+1).det := by
  rw [← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  intro x y e
  by_contra n
  have t : Eigen C (-1) := by
    refine ⟨x-y,sub_ne_zero.mpr n,?_⟩
    have q : (C+1) *ᵥ (x-y)=0 := by rw [mulVec_sub,e,sub_self]
    rw [add_mulVec,one_mulVec,← eq_neg_iff_add_eq_zero] at q
    rw [q,neg_one_smul]
  exact reciprocal_criterion.mp h ⟨-1,-1,t,t,by norm_num⟩

theorem omega_iff : Omega C ↔ ¬ Resonant C := by
  rw [Omega,← reciprocal_criterion]
  refine and_iff_right_of_imp (fun h => ?_)
  rw [lead,det_smul]
  simpa [isUnit_iff_ne_zero] using plus_unit h

theorem inverse_lead (h : Omega C) : (lead C)⁻¹=(4:ℂ) • (C+1)⁻¹ := by
  have w : lead C * ((4:ℂ) • (C+1)⁻¹)=1 := by
    rw [lead,Matrix.smul_mul,Matrix.mul_smul,mul_nonsing_inv _ (plus_unit h.2),
      smul_smul,inv_mul_cancel₀ (by norm_num),one_smul]
  calc
    _ = (lead C)⁻¹ * (lead C * ((4:ℂ) • (C+1)⁻¹)) := by rw [w,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,nonsing_inv_mul _ h.1,Matrix.one_mul]

theorem psi_formula (h : Omega C) (b c : Sq m) :
    psi b c C = second c C*C*first b C-c*first b C-second c C*b +
      (16:ℂ) • (((C+1)⁻¹ᵀ)^2) := by
  rw [psi,value,var_lead,inverse_lead h,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,show (4:ℂ)*4=16 by norm_num,sq]
end SP03.Stein
