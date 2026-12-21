module
public import SP03.AlgBridgeOrbit

/-! The rectangular factorization of a one-sided eigendirection. -/
@[expose] public section
noncomputable section
namespace SP03.Series.AlgBridge
open Matrix Gauge.Plane Gauge.Plane.Pole
variable {m : ℕ} {W : ComplexMat m} {d : Idx m → ℂ} {e : ℂ} {K : Block m}

def invB (d : Idx m → ℂ) := diagonal fun i => (minus d i)⁻¹
def L (d : Idx m → ℂ) (e : ℂ) := fromRows (invB d) (e • invB d)
def R (d : Idx m → ℂ) (e : ℂ) := fromCols (1 : Block m) (e • diagonal (ratio d))
def lift (d : Idx m → ℂ) (e : ℂ) (K : Block m) : ComplexMat m := L d e*K*R d e
def extract (d : Idx m → ℂ) := fromCols (diagonal (minus d)) (0 : Block m)

theorem diag_data (d : Idx m → ℂ) : diagonal d =
    fromBlocks (diagonal (plus d)) 0 0 (diagonal (minus d)) := by
  rw [fromBlocks_diagonal]
  congr 1
  funext i; cases i <;> rfl

theorem extract_left (a : AlgebraicIndependent ℚ d) (e : ℂ) :
    extract d * L d e=1 := by
  rw [extract,L,fromCols_mul_fromRows,zero_mul,add_zero,invB,diagonal_mul_diagonal]
  have h : ∀ i, minus d i ≠ 0 := fun _ => (distinct_data a).1 _
  simp [mul_inv_cancel₀ (h _)]

theorem eigen_left (d : Idx m → ℂ) (n : e*e= -1) : std m ℂ*L d e=e • L d e := by
  rw [L,std_blocks,fromBlocks_mul_fromRows]
  simp only [zero_mul,one_mul,zero_add,add_zero,Matrix.neg_mul]
  ext (i|i) j <;> simp [← mul_assoc,n]

theorem eigen_lift (d : Idx m → ℂ) (n : e*e= -1) (K : Block m) :
    std m ℂ * lift d e K=e • lift d e K := by
  rw [lift,← Matrix.mul_assoc,← Matrix.mul_assoc,eigen_left d n,
    Matrix.smul_mul,Matrix.smul_mul]

theorem left_gram (d : Idx m → ℂ) (n : e*e= -1) : (L d e)ᵀ * L d e=0 := by
  rw [L,transpose_fromRows,fromCols_mul_fromRows,transpose_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,n,neg_one_smul,add_neg_cancel]

theorem right_gram (d : Idx m → ℂ) (n : e*e= -1) :
    R d e * (R d e)ᵀ=diagonal (mass d) := by
  rw [R,transpose_fromCols,fromCols_mul_fromRows,transpose_smul,diagonal_transpose,
    transpose_one,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,n,
    neg_one_smul,diagonal_mul_diagonal]
  ext i j
  by_cases c : i=j
  · subst j
    simp [mass,sub_eq_add_neg]
  simp [c]

theorem right_iso (d : Idx m → ℂ) (e : ℂ) : R d e * std m ℂ * (R d e)ᵀ=0 := by
  rw [R,std_blocks,fromCols_mul_fromBlocks,transpose_fromCols,fromCols_mul_fromRows]
  simp

theorem left_dual (a : AlgebraicIndependent ℚ d) (n : e*e= -1) :
    R d e * std m ℂ= -(e • (diagonal d * L d e)ᵀ) := by
  rw [diag_data,R,L,std_blocks,fromCols_mul_fromBlocks,fromBlocks_mul_fromRows,transpose_fromRows]
  simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_neg,Matrix.mul_one,
    Matrix.mul_smul,add_zero,zero_add,invB,diagonal_mul_diagonal,transpose_smul,diagonal_transpose]
  have h : ∀ i, minus d i ≠ 0 := fun _ => (distinct_data a).1 _
  ext i (j|j) <;> simp [diagonal_apply,ratio,div_eq_mul_inv,mul_inv_cancel₀ (h _),←mul_assoc,n]

theorem right_dual (a : AlgebraicIndependent ℚ d) (n : e*e= -1) :
    (R d e * diagonal d) * std m ℂ= -(e • (R d e * diagonal d)) := by
  rw [diag_data,R,std_blocks,fromCols_mul_fromBlocks,fromCols_mul_fromBlocks]
  simp only [Matrix.mul_zero,Matrix.mul_neg,Matrix.mul_one,Matrix.one_mul,
    Matrix.smul_mul,add_zero,zero_add,diagonal_mul_diagonal]
  have h : ∀ i, minus d i ≠ 0 := fun _ => (distinct_data a).1 _
  ext i (j|j) <;> simp [ratio,div_mul_cancel₀ _ (h _),← mul_assoc,n]

theorem blocks_lift (d : Idx m → ℂ) (n : e*e= -1) (K : Block m) :
    lift d e K= fromBlocks (invB d*K) (e • (invB d*K*diagonal (ratio d)))
        (e • (invB d*K)) (-(invB d*K*diagonal (ratio d))) := by
  rw [lift,R,L,fromRows_mul,fromRows_mul_fromCols,Matrix.smul_mul,Matrix.mul_one,
    Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,n,neg_one_smul]

theorem core_lift (a : AlgebraicIndependent ℚ d) (n : e*e= -1) (K : Block m) :
    core d (lift d e K)=K := by
  rw [core,blocks_lift d n,corner]
  change diagonal (minus d)*(invB d*K)=K
  rw [← Matrix.mul_assoc]
  have h := extract_left a e
  rw [extract,L,fromCols_mul_fromRows,Matrix.zero_mul,add_zero] at h
  rw [h,Matrix.one_mul]

theorem lift_core (a : AlgebraicIndependent ℚ d) (n : e*e= -1)
    (s : std m ℂ * W=e • W) (h : Orth (diagonal d) Wᵀ) :
    lift d e (core d W)=W := by
  have t : invB d * core d W=corner W := by
    rw [core,← Matrix.mul_assoc,invB,diagonal_mul_diagonal]
    have b : ∀ i, minus d i ≠ 0 := fun _ => (distinct_data a).1 _
    simp [inv_mul_cancel₀ (b _)]
  rw [blocks_lift d n,t]
  ext (i|i) (j|j)
  · rfl
  · rw [fromBlocks_apply₁₂,Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal,
      ← mul_assoc,col_eigen a n s h]; rfl
  · rw [fromBlocks_apply₂₁,Matrix.smul_apply,smul_eq_mul,row_eigen s]; rfl
  · rw [fromBlocks_apply₂₂,Matrix.neg_apply,Matrix.mul_diagonal,paired_rows a n s h]; rfl

end SP03.Series.AlgBridge
end

