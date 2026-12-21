module
public import SP03.MatchingBlock

/-! Covariance of the ordinary-transpose Jacobian under orthogonal symplectic changes. -/
@[expose] public section
noncomputable section
namespace SP03.Matching
open Matrix
variable {m n : ℕ}

structure Rigid (P : ComplexMat m) : Prop where
  orth : Pᵀ * P = 1
  sp : Sp P
  rigid : ∀ D : Derivation ℚ ℂ ℂ, md D P=0

theorem rigid_one (m : ℕ) : Rigid (1 : ComplexMat m) := by
  refine ⟨by simp,by simp [Sp],?_⟩
  intro D
  ext i j
  by_cases h : i=j <;> simp [h,md]

def act (P Q M : ComplexMat m) := P*M*Qᵀ
variable {P Q X : ComplexMat m} (p : Rigid P) (q : Rigid Q)
include p q
theorem undo (M : ComplexMat m) : Pᵀ * act P Q M * Q = M := by
  rw [act,← Matrix.mul_assoc,← Matrix.mul_assoc,p.orth,one_mul,Matrix.mul_assoc,q.orth,mul_one]

theorem undo' (M : ComplexMat m) : act P Q (Pᵀ * M * Q) = M := by
  rw [act,← Matrix.mul_assoc,← Matrix.mul_assoc,mul_eq_one_comm.mp p.orth,one_mul,
    Matrix.mul_assoc,mul_eq_one_comm.mp q.orth,mul_one]

omit q in
theorem transform_j (A B : ComplexMat m) :
    (act P Q A)ᵀ * std m ℂ * act P Q B = act Q Q (Aᵀ * std m ℂ * B) := by
  simp only [act,transpose_mul,transpose_transpose,Matrix.mul_assoc,
    show ∀ R : ComplexMat m, Pᵀ * (std m ℂ * (P*R)) = std m ℂ * R from fun R => by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,show Pᵀ * std m ℂ * P = _ from p.sp]]

theorem transform_normal (A B : ComplexMat m) :
    (act P Q A)ᵀ * act P Q B * std m ℂ = act Q Q (Aᵀ * B * std m ℂ) := by
  have k : Qᵀ * std m ℂ = std m ℂ * Qᵀ := by
    calc
      Qᵀ * std m ℂ = Qᵀ * std m ℂ * Q * Qᵀ := by
        rw [Matrix.mul_assoc (Qᵀ * _),mul_eq_one_comm.mp q.orth,mul_one]
      _ = _ := by rw [show Qᵀ * std m ℂ * Q = _ from q.sp]
  simp only [act,transpose_mul,transpose_transpose,Matrix.mul_assoc,
    ← Matrix.mul_assoc Pᵀ P,p.orth,one_mul,k]

theorem transform_lin (U X H : ComplexMat m) :
    linMat (act P Q U) (act P Q X) (act P Q H) = act Q Q (linMat U X H) := by
  have sub (A B : ComplexMat m) : act P Q A - act P Q B = act P Q (A-B) := by
    simp only [act,Matrix.mul_sub,Matrix.sub_mul]
  simp only [linMat,altPart,normalPart,symPart,sub,transform_j p,transform_normal p q]
  simp only [act,transpose_mul,transpose_sub,transpose_transpose,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]

theorem preserve {d e : Idx m → ℂ} (h : act P Q (diagonal d)=diagonal e)
    (g : Good d X) : Good e (act P Q X) := by
  obtain ⟨s,t⟩ := polynomial_system.mp g.1
  rw [Good,← h,polynomial_system,Sp,transform_j p,show Xᵀ * std m ℂ * X = _ from s]
  have sub : act P Q (diagonal d)-act P Q X = act P Q (diagonal d-X) := by
    simp [act,Matrix.mul_sub,Matrix.sub_mul]
  refine ⟨⟨sp_reverse q.sp,?_⟩,?_⟩
  · rw [residual,sub,transform_normal p q]
    unfold skew residual at t
    rw [skew,act,transpose_mul,transpose_mul,transpose_transpose,t,
      neg_mul,mul_neg,Matrix.mul_assoc Q]
  · rw [injective_iff_map_eq_zero]
    intro H y
    let B := Pᵀ * H * Q
    have b : act P Q B=H := undo' p q _
    have j : act Q Q (linMat (diagonal d) X B)=0 := by
      rw [← transform_lin p q,b]
      exact y
    have z : linOp (diagonal d) X B=0 := by
      change linMat _ _ _ = 0
      rw [← undo q q (linMat _ _ _),j,mul_zero,zero_mul]
    rw [← b,g.2 (z.trans (map_zero _).symm),act,mul_zero,zero_mul]

theorem preserve_mobile (F : (Idx m → ℂ) → Idx m → ℂ)
    (h : ∀ d, act P Q (diagonal d)=diagonal (F d))
    (k : ∀ d, (∀ i, d i≠0) → ∀ i, F d i≠0) (g : Mobile X) : Mobile (act P Q X) := by
  obtain ⟨w,t,l,u⟩ := g
  refine ⟨F w,k w t,?_,?_⟩
  · rw [← h,transform_normal p q,skew,act,transpose_mul,transpose_mul,transpose_transpose,
      show ( (diagonal w)ᵀ * X * std m ℂ )ᵀ = _ from l,neg_mul,mul_neg,Matrix.mul_assoc Q]
  · intro D e i
    have z : md D X=0 := by
      rw [← undo p q X,md_mul,md_mul,md_tr,p.rigid,q.rigid,e]
      simp
    have y : md D (diagonal w)=0 := by
      rw [md_diag]
      ext a b
      simp [diagonal_apply,u D z]
    have j : md D (diagonal (F w))=0 := by
      rw [← h,act,md_mul,md_mul,md_tr,p.rigid,q.rigid,y]
      simp
    simpa [md] using congrArg (fun M : ComplexMat m => M i i) j

end SP03.Matching
