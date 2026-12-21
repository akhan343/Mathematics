module
public import SP03.PolarLength
public import SP03.CutTransfer

/-! A chart test at infinity that permits a nonempty projective zero set. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Polar.Chart
set_option maxHeartbeats 400000
open Matrix Gauge.Plane.Pole
variable {m : ℕ} {W P H : ComplexMat m}

def top (m : ℕ) (K : Type) [CommRing K] : Mat m K := fromBlocks 1 0 0 0

structure Kernel {K : Type} [CommRing K] (Y A : Mat m K) : Prop where
  support : top m K * A=A
  symm : (Y*A)ᵀ=Y*A
  intertwine : (Y*Compress.J₀ m K*A)ᵀ=Y*Compress.J₀ m K*A
  commute : Y*A*Compress.J₀ m K=Compress.J₀ m K*(Y*A)

structure Clean {K : Type} [CommRing K] (Y : Mat m K) : Prop where
  minor : Y.toBlocks₁₁.det≠0
  trivial : ∀ A, Kernel Y A → A=0

def pivot (Y : ComplexMat m) : ComplexMat m :=
  fromBlocks Y.toBlocks₁₁⁻¹ 0 0 0

theorem pivot_top (Y : ComplexMat m) : top m ℂ * pivot Y=pivot Y := by
  simp [pivot,top,fromBlocks_multiply]

theorem chart (a : Clean W) :
    ∃ B : Gauge.Sq m ℂ, pivot W * W = fromBlocks 1 B 0 0 := by
  refine ⟨W.toBlocks₁₁⁻¹ * W.toBlocks₁₂,?_⟩
  have e := Matrix.nonsing_inv_mul W.toBlocks₁₁ (isUnit_iff_ne_zero.mpr a.minor)
  unfold pivot
  conv_lhs => rhs; rw [← fromBlocks_toBlocks W]
  simp only [fromBlocks_multiply,Matrix.zero_mul,add_zero,e]

theorem decomposition (a : Clean W) (j : W*std m ℂ*Wᵀ=0) :
    pivot W*W-std m ℂ*(pivot W*W)ᵀ*std m ℂ=1 := by
  obtain ⟨B,b⟩ := chart a
  have e : (pivot W*W)*std m ℂ*(pivot W*W)ᵀ=0 := by
    rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (pivot W),Matrix.mul_assoc (pivot W),
      j,Matrix.mul_zero,Matrix.zero_mul]
  rw [b] at e ⊢
  have h : Bᵀ=B := by
    have v := congrArg Matrix.toBlocks₁₁ e
    simp [std_blocks,fromBlocks_multiply,fromBlocks_transpose] at v
    exact neg_add_eq_zero.mp v |>.symm
  simp [std_blocks,fromBlocks_multiply,fromBlocks_transpose,h,sub_eq_add_neg,fromBlocks_neg,
    fromBlocks_add,← fromBlocks_one]

theorem inner (a : Clean W) (j : W*std m ℂ*Wᵀ=0) :
    W*pivot W*W=W := by
  have e := congrArg (fun T => W*T) (decomposition a j)
  simpa only [transpose_mul,Matrix.mul_sub,← Matrix.mul_assoc,j,Matrix.zero_mul,sub_zero,
    Matrix.mul_one] using e

theorem right_error (a : Clean W) (j : W*std m ℂ*Wᵀ=0) {E : ComplexMat m}
    (h : E*(pivot W*W)=0) : E*std m ℂ*Eᵀ=0 := by
  let C := pivot W*W
  have k : E= -(E*std m ℂ*Cᵀ*std m ℂ) := by
    have u := congrArg (fun B => E*B) (decomposition a j)
    rw [Matrix.mul_sub,h,zero_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_one] at u
    exact u.symm
  have z : Cᵀ*Eᵀ=0 := by rw [← transpose_mul,h,transpose_zero]
  conv_lhs => lhs; lhs; rw [k]
  rw [Matrix.neg_mul,Matrix.mul_assoc _ (std m ℂ),std_square,Matrix.mul_neg,
    Matrix.mul_one,neg_neg,Matrix.mul_assoc,z,Matrix.mul_zero]


theorem intertwines (a : Clean W) (j : W*std m ℂ*Wᵀ=0) :
    (W*std m ℂ*pivot W)*(W*Wᵀ)= W*Wᵀ*(W*std m ℂ*pivot W)ᵀ := by
  let R := W*std m ℂ*pivot W
  have v : (W*std m ℂ-R*W)*(pivot W*W)=0 := by
    have t : R*W*(pivot W*W)=R*W := by rw [Matrix.mul_assoc,← Matrix.mul_assoc W,inner a j]
    rw [Matrix.sub_mul,t,← Matrix.mul_assoc]; exact sub_self _
  have e := right_error a j v
  symm
  simpa only [error_identity j,Matrix.mul_zero,Matrix.zero_mul,zero_add,sub_eq_zero,
    R] using e

theorem gram_zero (a : Clean W) (s : side 0 Wᵀ) : W*Wᵀ=0 := by
  obtain ⟨j,r⟩ := central_side_eq.mp s
  rw [transpose_transpose] at j
  unfold residual at r
  rw [zero_sub,transpose_neg,transpose_transpose,Matrix.neg_mul,Matrix.neg_mul] at r
  have c : W*Wᵀ*std m ℂ=std m ℂ*(W*Wᵀ) := by
    rw [skew,transpose_neg,neg_neg,transpose_mul,std_transpose,transpose_mul,
      transpose_transpose,Matrix.neg_mul,neg_neg] at r
    exact r.symm
  let Z := pivot W*(W*Wᵀ)
  have u : W*Z=W*Wᵀ := by
    rw [show Z=_ from rfl,← Matrix.mul_assoc,← Matrix.mul_assoc,inner a j]
  have e := a.trivial Z (by
    refine ⟨?_,?_,?_,?_⟩
    · unfold Z; rw [← Matrix.mul_assoc,pivot_top]
    · rw [u,transpose_mul,transpose_transpose]
    · change (W*std m ℂ*Z)ᵀ=W*std m ℂ*Z
      unfold Z
      rw [← Matrix.mul_assoc,intertwines a j,transpose_mul,transpose_transpose,transpose_mul W,transpose_transpose,intertwines a j]
    · rw [u]; exact c)
  rw [← u,e,Matrix.mul_zero]

theorem split_of (d : P*W-std m ℂ*(P*W)ᵀ*std m ℂ=1) (g : W*Wᵀ=0) :
    ∃ Q : ComplexMat m, P*W + Wᵀ*Q=1 := by
  let T := Pᵀ * std m ℂ
  have z : P*W - std m ℂ*Wᵀ*T=1 := by
    unfold T
    rw [transpose_mul] at d
    simpa only [Matrix.mul_assoc] using d
  have k : P*W*Wᵀ - std m ℂ*Wᵀ*T*Wᵀ=Wᵀ := by
    rw [← Matrix.sub_mul,z,Matrix.one_mul]
  rw [Matrix.mul_assoc P,g,Matrix.mul_zero,zero_sub] at k
  have e : Wᵀ*T*Wᵀ=std m ℂ*Wᵀ := by
    have v : std m ℂ*(-(std m ℂ*Wᵀ*T*Wᵀ))=std m ℂ*Wᵀ := congrArg (std m ℂ * ·) k
    simpa only [Matrix.mul_neg,← Matrix.mul_assoc,std_square,Matrix.neg_mul,
      Matrix.one_mul,neg_neg] using v
  refine ⟨-(T*Wᵀ*T),?_⟩
  rw [Matrix.mul_neg,← Matrix.mul_assoc Wᵀ,← Matrix.mul_assoc Wᵀ,e,← sub_eq_add_neg]
  exact z

theorem split (a : Clean W) (s : side 0 Wᵀ) :
    ∃ Q : ComplexMat m, pivot W*W + Wᵀ*Q=1 := by
  have j := (central_side_eq.mp s).1
  rw [transpose_transpose] at j
  exact split_of (decomposition a j) (gram_zero a s)
end SP03.Series.Polar.Chart
end
