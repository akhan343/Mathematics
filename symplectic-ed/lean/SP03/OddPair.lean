module
public import SP03.OddSupport

/-! Fixed points of the pair sign are precisely the block matrices. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open Series.Gauge.Plane.Pole Matching
namespace Recursion
variable {n : ℕ}

def sg (n : ℕ) (i : Idx (1+n)) : ℂ :=
  Sum.elim (fun _ => -1) (fun _ => 1) ((mergeIdx 1 n).symm i)

theorem invariant (A : ComplexMat 1) (B : ComplexMat n) (i j) :
    sg n i * block A B i j * sg n j = block A B i j := by
  obtain ⟨i,rfl⟩ := (mergeIdx 1 n).surjective i
  obtain ⟨j,rfl⟩ := (mergeIdx 1 n).surjective j
  rw [block_apply]
  rcases i with i|i <;> rcases j with j|j <;> simp [sg]

def sign (w : Weights n) : Signs (datum w) where
  s := sg n
  sq := by
    intro i
    obtain ⟨i,rfl⟩ := (mergeIdx 1 n).surjective i
    rcases i with i|i <;> simp [sg]
  form := by
    rw [← block_std]
    exact invariant _ _
  data := invariant _ _

variable {w : Weights n}
theorem decompose {X : ComplexMat (1+n)} (h : (sign w).act X=X) :
    ∃ A B, X=block A B := by
  refine ⟨X.submatrix (first n) (first n),X.submatrix (rest n) (rest n),?_⟩
  ext i j
  obtain ⟨i,rfl⟩ := (mergeIdx 1 n).surjective i
  obtain ⟨j,rfl⟩ := (mergeIdx 1 n).surjective j
  let a := mergeIdx 1 n
  have g : sg n (a i) * X (a i) (a j) * sg n (a j) = X (a i) (a j) :=
    ((sign w).entry _ _ _).symm.trans (congrArg (fun Y => Y (a i) (a j)) h)
  rw [block_apply]
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · simp [sg,a] at g
    exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp g.symm)
  · simp [sg,a] at g
    exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp g.symm)
  · rfl

theorem separate {A X : ComplexMat 1} {B Y : ComplexMat n}
    (k : critical (block A B) (block X Y)) : critical A X ∧ critical B Y := by
  rw [polynomial_system,Sp,skew,residual,← block_std,block_sub,block_tr,block_tr,
    block_mul,block_mul,block_mul,block_mul,block_tr,block_neg,block_inj,block_inj] at k
  exact ⟨polynomial_system.mpr ⟨k.1.1,k.2.1⟩,polynomial_system.mpr ⟨k.1.2,k.2.2⟩⟩

end Recursion

end SP03.Odd
