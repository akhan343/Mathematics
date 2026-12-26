module
public import SP03.SymAdaptOdd

/-! The actions of J on a Lagrangian frame and on its ordinary radical. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.Adapt
open Matrix
set_option maxHeartbeats 1000000
variable {K i r : Type} [Field K] [Fintype i] [DecidableEq i] [Fintype r] [DecidableEq r]
  {P J D Y N : Matrix i i K} {L R : Matrix i r K} {H : Matrix r i K}

structure Action (A T U X E V : Matrix r r K) : Prop where
  stable : Stable A U
  square : Kills A (U*U+1)
  anti : Kills A (T*U+U*T)
  val : X = -(U*T) - Vᵀ*A
  error : E = -(V + Vᵀ)

theorem spectral_anti (jt : Jᵀ = -J) (jj : J*J = -1)
    (n : N = Y*Dᵀ + J*D*Yᵀ*J) (s : Nᵀ = N) : N*J = -(J*N) := by
  have u := s
  rw [n,transpose_add,transpose_mul,transpose_transpose,transpose_mul,transpose_mul,
    transpose_mul,transpose_transpose,jt] at u
  rw [n]
  conv_rhs => rw [← u]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_neg,Matrix.neg_mul,neg_neg,Matrix.mul_assoc]
  rw [jj,Matrix.mul_neg,Matrix.mul_one,Matrix.mul_neg,Matrix.mul_neg,
    ← Matrix.mul_assoc J J,jj,Matrix.neg_mul,Matrix.one_mul]
  abel

theorem action (jt : Jᵀ = -J) (jj : J*J = -1) (pj : P*J = J*P)
    (pl : P*L = L) (hl : H*L = 1) (iso : Lᵀ*J*L = 0)
    (cover : L*H + supplement J L H*(Lᵀ*J) = P)
    (n : N = L*Rᵀ*Dᵀ + J*D*(L*Rᵀ)ᵀ*J) (s : Nᵀ = N) :
    Action (gram L) (Rᵀ*Dᵀ*L) (H*J*L) (Rᵀ*Dᵀ*J*L) (H*(J*N)*Hᵀ) (Rᵀ*Dᵀ*J*Hᵀ) := by
  let U := H*J*L
  let T := Rᵀ*Dᵀ*L
  let A := gram L
  let S := supplement J L H
  have z := spectral_anti jt jj n s
  have g : J*L = L*U - S*A := by
    have e := congrArg (· * (J*L)) cover
    rw [Matrix.add_mul,← Matrix.mul_assoc P,pj,Matrix.mul_assoc J,pl,
      Matrix.mul_assoc L,Matrix.mul_assoc S,Matrix.mul_assoc Lᵀ,← Matrix.mul_assoc J,
      jj,Matrix.neg_mul,Matrix.one_mul,Matrix.mul_neg,Matrix.mul_neg] at e
    simpa only [U,S,A,gram,Matrix.mul_assoc,sub_eq_add_neg] using e.symm
  have nl : N*L = L*T := by
    rw [n,transpose_mul,transpose_transpose,Matrix.add_mul,Matrix.mul_assoc _ J L,
      Matrix.mul_assoc (J*D),Matrix.mul_assoc R Lᵀ,← Matrix.mul_assoc Lᵀ,iso,Matrix.mul_zero,Matrix.mul_zero,add_zero]
    simp only [T, Matrix.mul_assoc]
  have jn : N*(J*L) = -(J*L*T) := by
    rw [← Matrix.mul_assoc,z,Matrix.neg_mul,Matrix.mul_assoc J,nl,Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Lᵀ*S,?_⟩
    have e := congrArg (Lᵀ * ·) g
    rw [← Matrix.mul_assoc,iso,Matrix.mul_sub,← Matrix.mul_assoc Lᵀ L,← Matrix.mul_assoc Lᵀ S] at e
    exact sub_eq_zero.mp e.symm
  · refine ⟨H*J*S,?_⟩
    have e : H*J*(J*L) = -1 := by
      rw [Matrix.mul_assoc H,← Matrix.mul_assoc J,jj,Matrix.neg_mul,Matrix.one_mul,
        Matrix.mul_neg,hl]
    rw [g,Matrix.mul_sub,← Matrix.mul_assoc _ L,← Matrix.mul_assoc _ S] at e
    change U*U + 1 = H*J*S*A
    rw [← sub_eq_zero,show U*U+1-H*J*S*A=U*U-H*J*S*A+1 by abel,e,neg_add_cancel]
  · refine ⟨H*N*S,?_⟩
    have e := congrArg (H * ·) jn
    rw [Matrix.mul_neg,← Matrix.mul_assoc H (J*L),← Matrix.mul_assoc H J] at e
    rw [g,Matrix.mul_sub,← Matrix.mul_assoc N L,nl,Matrix.mul_sub,← Matrix.mul_assoc _ (L*T),
      ← Matrix.mul_assoc H L,hl,Matrix.one_mul,← Matrix.mul_assoc N S,← Matrix.mul_assoc H (N*S),← Matrix.mul_assoc H N] at e
    rw [← sub_eq_zero]
    change T * U + U * T - H*N*S*A = 0
    rw [show T * U + U * T - H*N*S*A = T * U - H*N*S*A + U*T by abel,e,neg_add_cancel]
  · have e := congrArg (H * ·) jn
    rw [n,transpose_mul,transpose_transpose,Matrix.add_mul,Matrix.mul_add,
      ← Matrix.mul_assoc H (L*Rᵀ*Dᵀ),← Matrix.mul_assoc H (L*Rᵀ),← Matrix.mul_assoc H L,
      hl,Matrix.one_mul,Matrix.mul_assoc _ J (J*L),← Matrix.mul_assoc J J,
      jj,Matrix.neg_mul,Matrix.one_mul,Matrix.mul_neg,Matrix.mul_neg,Matrix.mul_neg] at e
    rw [eq_sub_iff_add_eq]
    simp only [transpose_mul,transpose_transpose,jt,Matrix.neg_mul,Matrix.mul_neg,
      gram,T,Matrix.mul_assoc] at e ⊢
    exact e
  · have n' : J*N = -(N*J) := by rw [z,neg_neg]
    have t' : Lᵀ * Hᵀ = 1 := by rw [← transpose_mul,hl,transpose_one]
    rw [n',Matrix.mul_neg,Matrix.neg_mul,n,Matrix.add_mul,Matrix.mul_assoc _ J J,jj,
      Matrix.mul_neg,Matrix.mul_one,transpose_mul,transpose_transpose,
      Matrix.mul_add,Matrix.add_mul,Matrix.mul_neg,Matrix.neg_mul,
      ← Matrix.mul_assoc H (L*Rᵀ*Dᵀ),← Matrix.mul_assoc H (L*Rᵀ),← Matrix.mul_assoc H L,hl,
      Matrix.one_mul,Matrix.mul_assoc H (J*D*(R*Lᵀ)),Matrix.mul_assoc (J*D),Matrix.mul_assoc R,t',
      Matrix.mul_one]
    simp only [transpose_mul,transpose_transpose,jt,Matrix.neg_mul,Matrix.mul_neg,
      Matrix.mul_assoc]

end SP03.SymmetricCut.Place.Adapt
end
