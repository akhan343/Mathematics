module
public import SP03.FourSplitLabelCounts

/-! A left symplectic scaling which multiplies the bilinear distance by minus one preserves regularity. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

namespace Imaginary
open Series.JointBridge
def r (i : I₄) := Complex.I * eps i
abbrev S : M := diagonal r

theorem phased : Phase r (-1) := by
  refine ⟨Or.inr rfl,fun i => ?_,fun i => ?_⟩
  · unfold r; rw [mul_mul_mul_comm,eps2,Complex.I_mul_I,mul_one]
  · cases i <;> simp [r,eps,parity]

theorem neg_sq : S * S = -1 := by
  rw [S,diagonal_mul_diagonal,show (fun i => r i*r i)=fun _ => -1 from funext phased.square]
  ext i j; by_cases h : i=j <;> simp [h]

theorem form : S * std 4 ℂ * S=std 4 ℂ := by
  ext i j
  rw [S,mul_diagonal,diagonal_mul]
  rcases i with i|i <;> rcases j with j|j <;> by_cases h : i=j <;>
    simp [std_blocks,h,r,eps,parity]

theorem slope (U X H : M) : linMat (S*U) (S*X) (S*H) = -(linMat U X H)ᵀ := by
  have tr : Sᵀ=S := diagonal_transpose _
  have a (V W : M) : (S*V)ᵀ * std 4 ℂ * (S*W) = Vᵀ * std 4 ℂ * W := by
    rw [transpose_mul,tr,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc S,
      ← Matrix.mul_assoc (S * std 4 ℂ),form,← Matrix.mul_assoc]
  have b (V W : M) : (S*V)ᵀ * (S*W) = -(Vᵀ * W) := by
    rw [transpose_mul,tr,Matrix.mul_assoc,← Matrix.mul_assoc S,neg_sq,Matrix.neg_mul,
      Matrix.one_mul,Matrix.mul_neg]
  have n : normalPart (S*U) (S*X) (S*H) = -normalPart U X H := by
    rw [normalPart,normalPart,← Matrix.mul_sub,b,b,Matrix.neg_mul,Matrix.neg_mul]
    abel
  have t : (altPart X H)ᵀ = - altPart X H := by
    simp only [altPart,transpose_add,transpose_mul,transpose_transpose,std_transpose,
      Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
    abel
  rw [linMat,linMat,n,transpose_add,t,show altPart (S*X) (S*H)=altPart X H by
    rw [altPart,altPart,a,a]]
  simp only [symPart,transpose_neg,transpose_add,transpose_transpose]
  abel

theorem scaled {X : M} (g : Good d X) : Good (rotate r d) (S * X) := by
  refine ⟨phased.iff_critical.mp g.1,?_⟩
  rw [injective_iff_map_eq_zero]
  intro Y h
  let H := -(S * Y)
  have e : S * H=Y := by rw [show H=-(S*Y) by rfl,Matrix.mul_neg,← Matrix.mul_assoc,
    neg_sq,Matrix.neg_mul,Matrix.one_mul,neg_neg]
  have a := slope (diagonal d) X H
  rw [e,show S * diagonal d=diagonal (rotate r d) from diagonal_mul_diagonal _ _] at a
  change linMat _ _ Y = 0 at h
  rw [a,neg_eq_zero,transpose_eq_zero] at h
  have q := g.2 (show linOp (diagonal d) X H=linOp (diagonal d) X 0 from h.trans (map_zero _).symm)
  rw [← e,q,Matrix.mul_zero]
end Imaginary

end SP03.Triple.FourSplit
end
