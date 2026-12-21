module
public import SP03.JetFrameCancel

/-! Explicit inverse of the finite part. Its only conditions beyond the
fixed row and column are the symmetric middle-block equations. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3000000
variable {K : Type} [Field K]

structure Shape (D : M K) : Prop where
  col : ∀ i, D i 0 = ![0,-(1+1),0,0] i
  row : ∀ i, D 3 i = ![0,0,0,1] i

structure Stationary (D : M K) (S Z : B K) : Prop where
  symS : Sᵀ=S
  symZ : Zᵀ=Z
  first : (D 2 1+S*D 1 1)ᵀ = -(D 2 1+S*D 1 1)
  second : (D 1 2+D 1 1*Z)ᵀ = -(D 1 2+D 1 1*Z)

def halfNeg (A : B K) := (2:K)⁻¹ • (-A)

def solve (D : M K) (S Z : B K) : Plan K :=
  let A := D 2 1 + S*D 1 1
  let N := (D 1 1-Z*A)ᵀ
  let H := D 1 2+Z*N
  let O := halfNeg (D 2 2+N+S*D 1 2)
  let P := D 2 3+1-S*Z+S*(D 1 3-Z)
  ⟨-(k*D 0 1),-(k*D 0 2),-(k*D 0 3),A,N,P,H,D 1 3-Z-Z*P,O,S,Z⟩

variable {D : M K} {S Z : B K}
theorem solve_valid (s : Stationary D S Z) : (solve D S Z).Valid := by
  refine ⟨s.symS,s.symZ,s.first,?_⟩
  let A := D 2 1 + S * D 1 1
  have a : Aᵀ = -A := s.first
  have e := s.second
  rw [transpose_add,transpose_mul,s.symZ] at e
  change (D 1 2 + Z * (D 1 1-Z*A)ᵀ)ᵀ = -(D 1 2+Z*(D 1 1-Z*A)ᵀ)
  rw [transpose_add,transpose_mul,transpose_transpose,s.symZ,transpose_sub,transpose_mul,
    a,s.symZ,Matrix.mul_sub,Matrix.sub_mul,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  rw [show (D 1 2)ᵀ= -(D 1 2 + D 1 1*Z)-Z*(D 1 1)ᵀ from eq_sub_of_add_eq e]
  abel

variable [CharZero K]
theorem twice_half (A : B K) : -halfNeg A - halfNeg A = A := by
  rw [halfNeg,sub_eq_add_neg,smul_neg,neg_neg,← two_smul K,smul_smul,mul_inv_cancel₀ two_ne_zero,one_smul]

theorem solved (s : Shape D) (S Z : B K) : (solve D S Z).finite = D := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Plan.finite,solve,s.col,s.row,k_left,twice_half]
  all_goals noncomm_ring

end SP03.Series.JetFrame
end
