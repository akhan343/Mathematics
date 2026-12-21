module
public import SP03.MovingConstants

/-! Symplectic adjoints for the construction of a prescribed lift. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {L : Type} [Field L] {A B : Mat m L}

def sharp (A : Mat m L) := -(std m L * Aᵀ * std m L)
def flipJ (A : Mat m L) := std m L * A * std m L

@[simp] theorem sharp_zero : sharp (0 : Mat m L) = 0 := by simp [sharp]
@[simp] theorem sharp_one : sharp (1 : Mat m L) = 1 := by simp [sharp]
@[simp] theorem sharp_add (A B : Mat m L) : sharp (A+B) = sharp A + sharp B := by
  simp [sharp,Matrix.mul_add,Matrix.add_mul,add_comm]
@[simp] theorem sharp_sub (A B : Mat m L) : sharp (A-B) = sharp A - sharp B := by
  simp only [sharp,transpose_sub,Matrix.mul_sub,Matrix.sub_mul]
  abel
@[simp] theorem sharp_smul (a : L) (A : Mat m L) : sharp (a • A) = a • sharp A := by
  simp [sharp]
@[simp] theorem sharp_mul (A B : Mat m L) : sharp (A*B) = sharp B*sharp A := by
  simp [sharp,Matrix.mul_assoc,← Matrix.mul_assoc (std m L) (std m L)]
@[simp] theorem sharp_sharp (A : Mat m L) : sharp (sharp A) = A := by
  simp [sharp,Matrix.mul_assoc,← Matrix.mul_assoc (std m L) (std m L)]
@[simp] theorem flip_flip (A : Mat m L) : flipJ (flipJ A) = A := by
  simp [flipJ,Matrix.mul_assoc,← Matrix.mul_assoc (std m L) (std m L)]
@[simp] theorem sharp_flip (A : Mat m L) : sharp (flipJ A) = -Aᵀ := by
  simp [sharp,flipJ,Matrix.mul_assoc,← Matrix.mul_assoc (std m L) (std m L)]
@[simp] theorem flip_add (A B : Mat m L) : flipJ (A+B) = flipJ A + flipJ B := by
  simp [flipJ,Matrix.mul_add,Matrix.add_mul]
@[simp] theorem flip_smul (a : L) (A : Mat m L) : flipJ (a • A) = a • flipJ A := by
  simp [flipJ]
theorem sharp_sp : Sp A ↔ sharp A * A = 1 := by
  constructor
  · intro h
    rw [sharp,neg_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,
      show Aᵀ * std m L * A = _ from h,std_square,neg_neg]
  · intro h
    have e := congrArg (std m L * ·) h
    simpa [sharp,← Matrix.mul_assoc,Sp] using e

theorem sharp_self : SelfAdj A ↔ sharp A = A := by
  constructor
  · intro h
    rw [sharp,Matrix.mul_assoc,show Aᵀ * std m L = _ from h,
      ← Matrix.mul_assoc,std_square,neg_mul,one_mul,neg_neg]
  · intro h
    simpa [sharp,← Matrix.mul_assoc,SelfAdj] using congrArg (std m L * ·) h

theorem sp_flip (h : Sp A) : Sp (flipJ A) := by
  rw [sharp_sp,sharp_flip,flipJ,neg_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    show Aᵀ * std m L * A = _ from h,std_square,neg_neg]

theorem rank_sharp (A : ComplexMat m) : (sharp A).rank = A.rank := by
  have u : IsUnit (std m ℂ).det := by
    rw [std,det_neg]; exact (isUnit_one.neg.pow _).mul (Matrix.isUnit_det_J _ _)
  rw [sharp,Matrix.rank_neg,rank_mul_eq_left_of_isUnit_det _ _ u,
    rank_mul_eq_right_of_isUnit_det _ _ u,rank_transpose]

theorem small_alt {A : ComplexMat m} (l : A.rank ≤ 1) : sharp A * A = 0 := by
  have e : Aᵀ*std m ℂ*A = 0 :=
    skew_small (by simp [skew,Matrix.mul_assoc]) ((rank_mul_le_right _ _).trans l)
  rw [sharp,neg_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,e,mul_zero,neg_zero]

theorem small_flip {Z : ComplexMat m} (l : Z.rank = 1) : (flipJ Z).rank = 1 := by
  rw [← rank_sharp,sharp_flip,Matrix.rank_neg,rank_transpose,l]

theorem rank_one_sandwich {H : ComplexMat m} (l : H.rank = 1) (C : ComplexMat m) :
    ∃ c : ℂ, H*C*H = c • H := by
  obtain ⟨A,B,rfl⟩ := H.exists_eq_mul_of_rank_le l.le
  refine ⟨(B*C*A) 0 0,?_⟩
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc B,← Matrix.mul_assoc (B*C)]
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_unique,Matrix.mul_apply,Fintype.sum_unique,
    Matrix.smul_apply,show (A*B) i j = A i 0 * B 0 j by
      rw [Matrix.mul_apply,Fintype.sum_unique]; rfl,
    show (default:Fin 1) = 0 from rfl,smul_eq_mul]
  ring

theorem small_inverse {H : ComplexMat m} (l : H.rank = 1) :
    ∃ C : ComplexMat m, C.rank ≤ 1 ∧ H*C*H = H := by
  obtain ⟨i,j,p⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra! e
    rw [show H = 0 from Matrix.ext e,Matrix.rank_zero] at l
    contradiction
  let C := single j (0:Fin 1) (H i j)⁻¹ * single (0:Fin 1) i (1:ℂ)
  obtain ⟨c,h⟩ := rank_one_sandwich l C
  have k := congrArg (fun M => M i j) h
  rw [show C = _ from rfl,← Matrix.mul_assoc,Matrix.mul_assoc _ (single _ i _),
    Matrix.mul_apply,Fintype.sum_unique,show (default:Fin 1) = 0 from rfl,mul_single_apply_same,single_mul_apply_same,
    Matrix.smul_apply,smul_eq_mul,mul_inv_cancel₀ p,one_mul,one_mul] at k
  refine ⟨C,?_,h.trans ?_⟩
  · exact (rank_le_iff_exists_eq_mul C 1).mpr ⟨single j 0 (H i j)⁻¹,single 0 i 1,rfl⟩
  · have t : c = 1 := mul_right_cancel₀ p (by rw [one_mul]; exact k.symm)
    rw [t,one_smul]

end SP03.Series
end
