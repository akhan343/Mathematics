module
public import SP03.PrimeSystem
public import SP03.Blocks

/-! Entrywise bounds for bilinear terms of the original symplectic quadrics. -/
@[expose] public section
noncomputable section
namespace SP03.Ball
open Matrix Metric PrimeLift
variable {m : ℕ} {U X Y H : ComplexMat m} {x y : Coords m} {r a b : ℝ}

theorem pixel (X : ComplexMat m) (i j : Idx m) : ‖X i j‖ ≤ ‖flat X‖ :=
  norm_le_pi_norm (flat X) (i,j)

theorem right (X : ComplexMat m) (i j : Idx m) :
    ‖(X*std m ℂ) i j‖=‖X i j.swap‖ := by
  rcases j with j|j <;> simp [std_blocks,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]

theorem left (X : ComplexMat m) (i j : Idx m) :
    ‖(std m ℂ*X) i j‖=‖X i.swap j‖ := by
  rcases i with i|i <;> simp [std_blocks,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]

theorem product (X Y : ComplexMat m) (h : ∀ i j, ‖Y i j‖ ≤ b) (i j) :
    ‖(Xᵀ * Y) i j‖ ≤ (2*m:ℝ)*‖flat X‖*b := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ _ : Idx m, ‖flat X‖*b := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [Matrix.transpose_apply,norm_mul]
      exact mul_le_mul (pixel X k i) (h k j) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [Idx];ring

theorem group_term (X Y : ComplexMat m) (i j) :
    ‖(Xᵀ*std m ℂ*Y) i j‖ ≤ (2*m:ℝ)*‖flat X‖*‖flat Y‖ := by
  rw [Matrix.mul_assoc]
  exact product _ _ (fun k l => by rw [left]; exact pixel _ _ _) _ _

theorem trace_term (X Y : ComplexMat m) (i j) :
    ‖(Xᵀ*Y*std m ℂ) i j‖ ≤ (2*m:ℝ)*‖flat X‖*‖flat Y‖ := by
  rw [right]
  exact product _ _ (pixel _) _ _

abbrev Pre (m : ℕ) := ComplexMat m →ₗ[ℂ] Coords m

/-- The norm bound in the split list of alternating and symmetric entries. -/
def Bound (B : Pre m) (b : ℝ) :=
  ∀ A S : ComplexMat m, Aᵀ= -A → Sᵀ=S →
    ∀ c : ℝ, 0≤c → (∀ i j, ‖A i j‖ ≤ c) → (∀ i j, ‖S i j‖ ≤ c) →
      ‖B (A+S)‖ ≤ b*c


def changeAt (Y H : ComplexMat m) := Hᵀ*Y*std m ℂ + Yᵀ*H*std m ℂ

theorem change_bound (Y H : ComplexMat m) (i j) :
    ‖changeAt Y H i j‖ ≤ (4*m:ℝ)*‖flat Y‖*‖flat H‖ := by
  rw [changeAt,Matrix.add_apply]
  refine (norm_add_le _ _).trans ?_
  linarith only [trace_term H Y i j,trace_term Y H i j]

theorem slope_bound {B : Pre m} (hb : Bound B b) (U X Y H : ComplexMat m) :
    ‖B (slope U Y H - slope U X H)‖ ≤ (8*m*b:ℝ)*‖flat (Y-X)‖*‖flat H‖ := by
  let V := Y-X
  let A := Hᵀ*std m ℂ*V+Vᵀ*std m ℂ*H
  let S := -(changeAt V H+(changeAt V H)ᵀ)
  have h : slope U Y H - slope U X H=A+S := by
    simp only [PrimeLift.slope,A,S,changeAt,V,std,transpose_add,transpose_sub,Matrix.sub_mul,Matrix.mul_sub]
    abel
  have k : Aᵀ= -A := by
    simp only [A,transpose_add,transpose_mul,transpose_transpose,std_transpose,
      Matrix.neg_mul,Matrix.mul_neg,← Matrix.mul_assoc,neg_add,add_comm]
  have t : Sᵀ=S := by simp only [S,transpose_neg,transpose_add,transpose_transpose,add_comm]
  rw [h,show (8*m*b:ℝ)*‖flat (Y-X)‖*‖flat H‖=b*(8*m*‖flat V‖*‖flat H‖) by
    dsimp [V];ring]
  apply hb A S k t _ (by positivity)
  · intro i j
    dsimp only [A]
    rw [Matrix.add_apply]
    refine (norm_add_le _ _).trans ?_
    have z : 0≤(2*m:ℝ)*‖flat V‖*‖flat H‖ := by positivity
    linarith only [group_term H V i j,group_term V H i j,z]
  · intro i j
    dsimp only [S]
    rw [Matrix.neg_apply,norm_neg,Matrix.add_apply,Matrix.transpose_apply]
    refine (norm_add_le _ _).trans ?_
    linarith only [change_bound V H i j,change_bound V H j i]

end SP03.Ball
end
