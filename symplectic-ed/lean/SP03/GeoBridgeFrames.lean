module
public import SP03.FlagRegular

/-! Infinitesimal symplectic generators span the tangent space of every full isotropic frame. An arbitrary core, possibly singular, is allowed. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags.Bridge
open Matrix Gauge
variable {m r : ℕ} {U Z W : ComplexMat m} {A B : Tall m r ℂ} {K : Sq r ℂ}

def algebra (m : ℕ) : Submodule ℂ (ComplexMat m) where
  carrier := {H | lie H}
  zero_mem' := by simp [lie]
  add_mem' := by
    intro H L p q
    change lie H at p
    change lie L at q
    change lie (H+L)
    rw [lie,transpose_add,Matrix.add_mul,Matrix.mul_add,add_add_add_comm,p,q,zero_add]
  smul_mem' := by
    intro a H p
    change lie H at p
    change lie (a • H)
    rw [lie,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,← smul_add,p,smul_zero]

abbrev G (m : ℕ) := ↥(algebra m)
abbrev Dir (m r : ℕ) := G m × G m × Sq r ℂ

theorem transpose_lie {H : ComplexMat m} (h : lie H) : lie Hᵀ := by
  obtain ⟨S,s,k⟩ := lie_iff.mp h
  rw [lie,transpose_transpose,k,transpose_mul,s,std_transpose,
    Matrix.mul_neg,Matrix.mul_neg,Matrix.mul_assoc,add_neg_cancel]

theorem comm_lie {H L : ComplexMat m} (h : lie H) (l : lie L) : lie (H*L-L*H) := by
  have g := eq_neg_of_add_eq_zero_left h
  have t := eq_neg_of_add_eq_zero_left l
  rw [lie,transpose_sub,transpose_mul,transpose_mul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_assoc,Matrix.mul_assoc,g,t,Matrix.mul_neg,Matrix.mul_neg,
    ← Matrix.mul_assoc Lᵀ,← Matrix.mul_assoc Hᵀ,g,t]
  simp only [Matrix.neg_mul,Matrix.mul_assoc,neg_neg]
  abel

theorem acts {H : ComplexMat m} (h : lie H) (A : Tall m r ℂ) :
    variation A (H*A) := by
  rw [variation,transpose_mul,Matrix.mul_assoc Aᵀ Hᵀ,
      eq_neg_of_add_eq_zero_left h,Matrix.mul_neg,Matrix.neg_mul,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,neg_add_cancel]

theorem lift_frame {P : Tall m r ℂ} (a : LeftInv A) (p : variation A P) :
    ∃ X : G m, X.val*A=P := by
  obtain ⟨E,e⟩ := a
  let C := -(std m ℂ*P)
  have k : Cᵀ*A = Aᵀ*C := by
    rw [show C= _ from rfl,transpose_neg,transpose_mul,std_transpose,Matrix.mul_neg,
      neg_neg,Matrix.mul_neg,← Matrix.mul_assoc]
    exact eq_neg_of_add_eq_zero_left p
  let S := C*Eᵀ + E*Cᵀ - E*(Aᵀ*C)*Eᵀ
  have s : Sᵀ=S := by
    have d : (Aᵀ*C)ᵀ=Aᵀ*C := by rw [transpose_mul,transpose_transpose,k]
    rw [show S= _ from rfl,transpose_sub,transpose_add,transpose_mul,transpose_mul,transpose_mul,
      transpose_transpose,transpose_transpose,transpose_mul,d,← Matrix.mul_assoc]
    unfold S
    abel
  refine ⟨⟨std m ℂ*S,lie_iff.mpr ⟨S,s,rfl⟩⟩,?_⟩
  change std m ℂ*S*A=P
  have z : S*A=C := by
    rw [show S= _ from rfl,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_assoc,
      Matrix.mul_assoc,Matrix.mul_assoc,e,k,Matrix.mul_one,Matrix.mul_one,add_sub_cancel_right]
  rw [Matrix.mul_assoc,z,show C= _ from rfl,Matrix.mul_neg,← Matrix.mul_assoc,
    std_square,Matrix.neg_mul,Matrix.one_mul,neg_neg]

theorem derive_lie (d : Derivation ℚ ℂ ℂ) {H : ComplexMat m} (h : lie H) : lie (md d H) := by
  have e := congrArg (diff (deriv d)) h
  rw [show ∀ A B : ComplexMat m, diff (deriv d) (A+B)=diff (deriv d) A + diff (deriv d) B by
    intro X Y; ext i j; exact map_add (deriv d) (X i j) (Y i j), dmul (deriv_rule d),dmul (deriv_rule d),
    dtr,show diff (deriv d) (std m ℂ) = 0 from md_std d,dnil,Matrix.mul_zero,
    Matrix.zero_mul,add_zero,zero_add] at e
  exact e

end SP03.Series.Flags.Bridge
end
