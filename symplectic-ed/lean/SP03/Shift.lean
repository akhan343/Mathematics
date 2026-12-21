module
public import SP03.RegularOpen

/-! A differential criterion for regularity, including for data constrained
to a proper block subspace. The proof applies to all matrix directions. -/
@[expose] public section
noncomputable section
namespace SP03
open Matrix Module
variable {m : ℕ} {U X H : ComplexMat m} {D : Derivation ℚ ℂ ℂ}

def ShiftAt (U X : ComplexMat m) (D : Derivation ℚ ℂ ℂ) :=
  md D U = std m ℂ * X * std m ℂ ∧ md D X = 0

theorem shift_fixed (c : critical U X) (b : Function.Injective (linOp U X))
    (h : md D U = std m ℂ * X * std m ℂ) : ShiftAt U X D := by
  obtain ⟨sp,s⟩ := polynomial_system.mp c
  have j : (md D U)ᵀ * X * std m ℂ = -std m ℂ := by
    rw [h,transpose_mul,transpose_mul,std_transpose,mul_neg,neg_mul_neg,
      Matrix.mul_assoc (std m ℂ) (Xᵀ * std m ℂ) X,show Xᵀ * std m ℂ * X = _ from sp,
      std_square,neg_mul,one_mul]
  have a := deriv_skew _ D s
  rw [deriv_residual,j,symPart,transpose_add,transpose_neg,std_transpose] at a
  refine ⟨h,b ?_⟩
  rw [map_zero]
  change linMat _ _ _ = 0
  rw [linMat,deriv_alt sp,zero_add,symPart]
  convert a using 1
  abel

theorem null_tangent (h : linOp U X H = 0) : altPart X H = 0 := by
  have alt : (altPart X H)ᵀ = -altPart X H := by
    simp [altPart,Matrix.mul_assoc,add_comm]
  change altPart X H + symPart (normalPart U X H) = 0 at h
  have t := congrArg Matrix.transpose h
  rw [transpose_add,alt,symPart,transpose_add,transpose_transpose,transpose_zero,
    add_comm (normalPart U X H)ᵀ] at t
  have diff := add_right_cancel (h.trans t.symm)
  ext i j
  have e : altPart X H i j = -altPart X H i j := congrArg (fun M : ComplexMat m => M i j) diff
  exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp e)

theorem md_add (D : Derivation ℚ ℂ ℂ) (A B : ComplexMat m) :
    md D (A+B) = md D A + md D B := Matrix.map_add D (map_add D) A B
theorem md_sub (D : Derivation ℚ ℂ ℂ) (A B : ComplexMat m) :
    md D (A-B) = md D A - md D B := Matrix.map_sub D (map_sub D) A B
theorem md_tr (D : Derivation ℚ ℂ ℂ) (A : ComplexMat m) : md D Aᵀ = (md D A)ᵀ := rfl
theorem md_zero (D : Derivation ℚ ℂ ℂ) : md D (0 : ComplexMat m) = 0 :=
  Matrix.map_zero D (map_zero D)
theorem md_twice (D : Derivation ℚ ℂ ℂ) (A : ComplexMat m) (n : ℕ) :
    md D (-(n • A)) = -(n • md D A) := by
  ext i j
  simp only [md,Matrix.map_apply,Matrix.neg_apply,Matrix.smul_apply,map_neg,map_nsmul]

theorem shift_tangent (s : ShiftAt U X D) (H : ComplexMat m) :
    md D (altPart X H) = altPart X (md D H) := by
  simp only [altPart,md_add,md_mul,md_tr,s.2,md_std,transpose_zero,
    Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]

theorem shift_lin (s : ShiftAt U X D) (H : ComplexMat m) :
    md D (linOp U X H) =
      linOp U X (md D H) + symPart ((std m ℂ * X * std m ℂ)ᵀ * H * std m ℂ) := by
  have e : md D (normalPart U X H) =
      normalPart U X (md D H) + (std m ℂ * X * std m ℂ)ᵀ * H * std m ℂ := by
    simp only [normalPart,md_sub,md_mul,md_tr,s.1,s.2,md_std,Matrix.mul_zero,
      add_zero,sub_zero,Matrix.add_mul]
    abel
  change md D (linMat U X H) = linMat U X (md D H) + _
  simp only [linMat,symPart,md_add,shift_tangent s,md_tr,e,transpose_add]
  abel

/-- Left and right multiplication convert the variation of the Hessian
on the tangent space into twice the identity. -/
def shiftOp (U X : ComplexMat m) : End ℂ (ComplexMat m) where
  toFun H := X * linOp U X H * std m ℂ
  map_add' A B := by rw [map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' c H := by rw [map_smul,Matrix.mul_smul,Matrix.smul_mul]; rfl

theorem shift_commute (sp : Sp X) (s : ShiftAt U X D) (t : altPart X H = 0) :
    md D (shiftOp U X H) = shiftOp U X (md D H) + (H+H) := by
  let J := std m ℂ
  let B := Xᵀ * J * H
  have bt : Bᵀ = B := by
    unfold B J
    rw [transpose_mul,transpose_mul,std_transpose,transpose_transpose,neg_mul,
      mul_neg,← Matrix.mul_assoc,eq_neg_of_add_eq_zero_left t,neg_neg]
  have e : (J * X * J)ᵀ * H * J = J * B * J := by
    simp only [B,J,transpose_mul,std_transpose,mul_neg,neg_mul,neg_neg,Matrix.mul_assoc]
  have q : (J * B * J)ᵀ = J * B * J := by
    simp only [J,transpose_mul,std_transpose,bt,neg_mul,mul_neg,neg_neg,Matrix.mul_assoc]
  have r : X * (J * B * J) * J = H := by
    simp only [B,J,← Matrix.mul_assoc,sp_reverse sp,std_square,neg_mul,one_mul]
    rw [Matrix.mul_assoc,std_square,mul_neg,mul_one,neg_neg]
  change md D (X * linOp U X H * J) = X * linOp U X (md D H) * J + _
  rw [md_mul,md_mul,s.2,md_std,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
    shift_lin s,e,symPart,q,Matrix.mul_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,r]

theorem shift_injective (sp : Sp X) (s : ShiftAt U X D) :
    Function.Injective (linOp U X) := by
  rw [injective_iff_map_eq_zero]
  intro H h
  by_contra ne
  let L := shiftOp U X
  have step (A : ComplexMat m) (a : altPart X A = 0) : altPart X (md D A) = 0 := by
    rw [← shift_tangent s,a,md_zero]
  have recu : ∀ n : ℕ, ∃ A : ComplexMat m, altPart X A = 0 ∧
      (L^(n+1)) A = 0 ∧ (L^n) A ≠ 0 ∧ L (md D A) = -((2*(n+1)) • A) := by
    intro n
    induction n with
    | zero =>
      have k : L H = 0 := by
        change X * linOp U X H * std m ℂ = 0
        rw [h,Matrix.mul_zero,Matrix.zero_mul]
      have a := null_tangent h
      have w : md D (L H) = L (md D H) + (H+H) := shift_commute sp s a
      rw [k,md_zero] at w
      exact ⟨H,a,by simpa using k,by simpa,by
        rw [eq_neg_of_add_eq_zero_left w.symm,Nat.zero_add,Nat.mul_one,two_smul]⟩
    | succ n ih =>
      obtain ⟨A,a,hi,lo,r⟩ := ih
      have b := step A a
      refine ⟨md D A,b,?_,?_,?_⟩
      · rw [pow_succ,mul_apply_eq_comp,r,map_neg,map_nsmul,hi,smul_zero,neg_zero]
      · rw [pow_succ,mul_apply_eq_comp,r,map_neg,map_nsmul,neg_ne_zero]
        rw [← Nat.cast_smul_eq_nsmul ℂ]
        exact smul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) lo
      · have w : md D (L (md D A)) = L (md D (md D A)) + (md D A + md D A) :=
          shift_commute sp s b
        rw [r,md_twice] at w
        rw [Nat.mul_add 2 (n+1) 1, Nat.mul_one,add_smul,two_smul]
        rw [eq_sub_of_add_eq w.symm]
        abel
  let k := finrank ℂ (ComplexMat m)
  obtain ⟨A,_,hi,lo,_⟩ := recu k
  exact lo (End.ker_pow_le_ker_pow_finrank L (k+1) hi)

theorem shift_regular {u x : Coords m} (sp : Sp (matrixOf x))
    (s : ShiftAt (matrixOf u) (matrixOf x) D) :
    RegularAt (fullSystem u) x :=
  regular_of_surj (LinearMap.surjective_of_injective (shift_injective sp s))

end SP03
end
