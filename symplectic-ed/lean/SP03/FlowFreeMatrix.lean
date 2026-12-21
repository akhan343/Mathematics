module
public import SP03.FlowFreeNumber

/-! Correctness of both matrix computations before division by the dyadic scales. -/
@[expose] public section
noncomputable section
namespace SP03.FlowFree
open Matrix PrimeLift
set_option maxHeartbeats 1500000

def valMat (X : Grid ℕ) : ComplexMat 4 := X.map val
def MatRep (l : ℕ) (A : Grid Lane) (M : ComplexMat 4) : Prop :=
  ∀ i j, Represents l (A i j) (M i j)

theorem valMat_add (A B : Grid ℕ) : valMat (A+B) = valMat A + valMat B :=
  Matrix.ext fun i j => val_add (A i j) (B i j)
theorem valMat_sub (A B : Grid ℕ) : valMat (A-B) = valMat A - valMat B :=
  Matrix.ext fun i j => val_sub (A i j) (B i j)
theorem valMat_tr (A : Grid ℕ) : valMat Aᵀ = (valMat A)ᵀ := rfl

theorem valMat_prod (A B : Grid ℕ) : valMat (prod A B) = valMat A * valMat B := by
  ext i j
  simp only [valMat,Matrix.map_apply,prod,Matrix.of_apply,val_add,val_mix,Matrix.mul_apply,
    Fintype.sum_sum_type,Fin.sum_univ_four]

theorem right_inl (Y : ComplexMat 4) (i : Idx 4) (j : Fin 4) :
    (Y * std 4 ℂ) i (.inl j) = -Y i (.inr j) := by
  simp [Matrix.mul_apply,std,Matrix.J,Matrix.one_apply]
theorem right_inr (Y : ComplexMat 4) (i : Idx 4) (j : Fin 4) :
    (Y * std 4 ℂ) i (.inr j) = Y i (.inl j) := by
  simp [Matrix.mul_apply,std,Matrix.J,Matrix.one_apply]
theorem valMat_right (A : Grid ℕ) : valMat (right A) = valMat A * std 4 ℂ := by
  ext i j
  cases j with
  | inl j => rw [right_inl]; exact val_neg _
  | inr j => rw [right_inr]; rfl

theorem valMat_diag (d : Idx 4 → Gaussian) : valMat (diagonal d) = diagonal (fun i => val (d i)) := by
  ext i j
  by_cases e : i=j
  · subst j; simp [valMat]
  · simp only [valMat,map_apply,diagonal_apply_ne _ e,val_zero]

theorem valMat_scale :
    valMat (diagonal fun _ => ⟨2^288,0,0,0⟩) = (2:ℂ)^288 • (1 : ComplexMat 4) := by
  rw [valMat_diag]
  ext i j
  by_cases e : i=j
  · subst j
    simp only [diagonal_apply_eq,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
      val,Nat.cast_zero,Nat.cast_pow,Nat.cast_ofNat,sub_zero,zero_mul,add_zero]
  · rw [diagonal_apply_ne _ e,Matrix.smul_apply,Matrix.one_apply_ne e,smul_zero]

theorem lhs_ok (D X : Grid ℕ) : valMat (lhs D X) =
    eqs (valMat D) (valMat X) + (1-(2:ℂ)^288) • std 4 ℂ := by
  simp only [lhs,valMat_add,valMat_sub,valMat_right,valMat_tr,valMat_prod,valMat_scale,
    Matrix.smul_mul,Matrix.one_mul,sub_smul,one_smul,eqs,std]
  abel

variable {l : ℕ} {H G : Grid Lane} {Y Z : ComplexMat 4}
theorem MatRep.add (h : MatRep l H Y) (g : MatRep l G Z) : MatRep l (H+G) (Y+Z) :=
  fun i j => (h i j).add (g i j)
theorem MatRep.sub (h : MatRep l H Y) (g : MatRep l G Z) : MatRep l (H-G) (Y-Z) :=
  fun i j => (h i j).sub (g i j)
theorem MatRep.tr (h : MatRep l H Y) : MatRep l Hᵀ Yᵀ := fun i j => h j i

theorem MatRep.prod (A : Grid ℕ) (h : MatRep l H Y) :
    MatRep l (FlowFree.prod A H) (valMat A * Y) := by
  intro i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_four,Fin.sum_univ_four]
  have v (k : Idx 4) := (h k j).mix (A i k)
  exact ((((v _).add (v _)).add (v _)).add (v _)).add ((((v _).add (v _)).add (v _)).add (v _))

theorem MatRep.right (h : MatRep l H Y) : MatRep l (FlowFree.right H) (Y * std 4 ℂ) := by
  intro i j
  cases j with
  | inl j => rw [right_inl]; exact (h i _).neg
  | inr j => rw [right_inr]; exact h i _

theorem applyJac_ok (D X : Grid ℕ) {l : ℕ} {H : Grid Lane} {Y : ComplexMat 4}
    (h : MatRep l H Y) : MatRep l (applyJac D X H)
      (PrimeLift.slope (valMat D) (valMat X) Y) := by
  have a := h.prod (right Xᵀ)
  have b := (h.prod (D-X)ᵀ).right.sub (h.prod Xᵀ).tr.right
  have r := (a.sub a.tr).add (b.add b.tr)
  simp only [valMat_right,valMat_tr,valMat_sub,transpose_mul,transpose_transpose,
    std_transpose,Matrix.neg_mul,Matrix.mul_neg,sub_neg_eq_add] at r
  simp only [PrimeLift.slope]
  simp only [std,Matrix.mul_assoc] at r ⊢
  convert r using 1
  · rfl
  · rw [add_comm (Yᵀ * _)]

#print axioms lhs_ok
#print axioms applyJac_ok
end SP03.FlowFree

