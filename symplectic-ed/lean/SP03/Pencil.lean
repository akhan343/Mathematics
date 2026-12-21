module
public import SP03.LinearCount
public import SP03.Tangent

/-! A submersion for splitting a symplectically self-adjoint pencil.
The diagonal datum proves dominance and is never used as a generic
squared-distance datum. -/
@[expose] public section
noncomputable section
namespace SP03.Pencil
open Matrix
variable {m : ℕ}

def refMat (d : Fin m → ℂ) : ComplexMat m := halves 1 (diagonal d)
def jd (d : Fin m → ℂ) := std m ℂ * paired d

theorem gram_ref (d : Fin m → ℂ) : gram (refMat d) = jd d := by
  simp only [gram,refMat,jd,paired,halves,std_blocks,fromBlocks_multiply,fromBlocks_transpose]
  simp

@[simp] theorem jd_skew (d : Fin m → ℂ) : (jd d)ᵀ = -jd d := by
  rw [← gram_ref]
  simp [gram,Matrix.mul_assoc]

theorem jd_commute (d : Fin m → ℂ) : jd d = paired d * std m ℂ := by
  simp only [jd,paired,halves,std_blocks,fromBlocks_multiply]
  simp

theorem jd_add (d f : Fin m → ℂ) (c : ℂ) :
    jd (d+c • f) = jd d + c • jd f := by
  rw [jd,jd,jd,← Matrix.mul_smul,← Matrix.mul_add]
  congr 1
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [paired,halves,diagonal_apply] <;> split <;> simp

abbrev halfIdx (i : Idx m) : Fin m := Sum.elim id id i

theorem paired_diag (d : Fin m → ℂ) : paired d = diagonal (fun i => d (halfIdx i)) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [paired,halves,halfIdx,diagonal_apply]

def divide (d : Fin m → ℂ) (C : ComplexMat m) : ComplexMat m :=
  of fun i j => C i j / (d (halfIdx i) - d (halfIdx j))
def adjust (C : ComplexMat m) (i : Fin m) := -C (.inl i) (.inr i)

theorem divide_symm (d : Fin m → ℂ) {C : ComplexMat m} (s : skew C) :
    (divide d C)ᵀ = divide d C := by
  ext i j
  have t : C j i = -C i j := congrArg (fun M : ComplexMat m => M i j) s
  simp only [transpose_apply,divide,of_apply,t,neg_div,← div_neg,neg_sub]

theorem commutator {d : Fin m → ℂ} (inj : Function.Injective d)
    {C : ComplexMat m} (s : skew C) :
    paired d * divide d C - (paired d * divide d C)ᵀ - jd (adjust C) = C := by
  have sk (i j) : C j i = -C i j := congrArg (fun M : ComplexMat m => M i j) s
  have diag (i) : C i i = 0 := add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp (sk i i))
  rw [transpose_mul,divide_symm d s,paired_diag,diagonal_transpose]
  ext i j
  rw [Matrix.sub_apply,Matrix.sub_apply,diagonal_mul,mul_diagonal,mul_comm (divide _ _ _ _),
    ← sub_mul,divide,of_apply]
  by_cases e : halfIdx i = halfIdx j
  · rw [e,sub_self,zero_mul,zero_sub]
    rcases i with i|i <;> rcases j with j|j <;>
      simp only [halfIdx,Sum.elim_inl,Sum.elim_inr,id_eq] at e <;> subst j <;>
      simp [jd,std_blocks,paired,halves,adjust,diag]
    exact (sk _ _).symm
  · rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (inj.ne e))]
    suffices jd (adjust C) i j = 0 by rw [this,sub_zero]
    rcases i with i|i <;> rcases j with j|j <;>
      simp only [halfIdx,Sum.elim_inl,Sum.elim_inr,id_eq] at e <;>
      simp [jd,std_blocks,paired,halves,e]

def anti (A : ComplexMat m) := A - Aᵀ
def half (A : ComplexMat m) := (2:ℂ)⁻¹ • A
theorem split (A : ComplexMat m) : anti (half A) + symPart (half A) = A := by
  rw [anti,symPart,sub_add_add_cancel,half,← add_smul]
  norm_num

theorem anti_skew (A : ComplexMat m) : skew (anti A) := by simp [skew,anti,neg_sub]
theorem anti_add (A B : ComplexMat m) : anti (A+B) = anti A + anti B := by
  simp only [anti,transpose_add]; abel

theorem simultaneous {d : Fin m → ℂ} (inj : Function.Injective d)
    (A B : ComplexMat m) :
    ∃ (H P Q : ComplexMat m) (e : Fin m → ℂ),
      altPart 1 H + symPart P = A ∧
      altPart (refMat d) (refMat d * H) - jd e + symPart Q = B := by
  let C := anti (half B) - anti (paired d * half A)
  have sk : skew C := by
    unfold C
    rw [skew,transpose_sub,show (anti _)ᵀ = _ from anti_skew _,show (anti _)ᵀ = _ from anti_skew _]
    abel
  let M := half A + divide d C
  let H := -(std m ℂ * M)
  have solve : std m ℂ * H = M := by
    rw [show H = _ from rfl,mul_neg,← Matrix.mul_assoc,std_square,neg_mul,one_mul,neg_neg]
  have first : altPart 1 H = anti M := by
    rw [← solve]; simp [altPart,anti,sub_eq_add_neg,add_comm]
  have second : altPart (refMat d) (refMat d*H) = anti (paired d * M) := by
    have a : (refMat d)ᵀ * std m ℂ * (refMat d * H) = paired d * M := by
      rw [← Matrix.mul_assoc,← gram,gram_ref,jd_commute,Matrix.mul_assoc,solve]
    rw [← a]; simp [altPart,anti,Matrix.mul_assoc,sub_eq_add_neg,add_comm]
  refine ⟨H,half A,half B,adjust C,?_,?_⟩
  · rw [first,show M = _ from rfl,anti_add,show anti (divide d C) = 0 by
      rw [anti,divide_symm d sk,sub_self],add_zero,split]
  · have h : anti (paired d * divide d C) - jd (adjust C) = C := commutator inj sk
    rw [second,show M = _ from rfl,Matrix.mul_add,anti_add,add_sub_assoc,h,
      show C = _ from rfl,add_sub_cancel,split]

end SP03.Pencil
end
