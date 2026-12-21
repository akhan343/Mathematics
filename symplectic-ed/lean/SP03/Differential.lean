module
public import SP03.ActualFamily
public import SP03.Valuation
public import SP03.DataDeriv

/-! The full Jacobian in the unknown matrix. Differentiation with
respect to independent entries of the data supplies its symmetric part. -/
@[expose] public section
noncomputable section
namespace SP03
open Matrix
variable {m : ℕ} {X U : ComplexMat m}

def altPart (X H : ComplexMat m) := Hᵀ * std m ℂ * X + Xᵀ * std m ℂ * H
def normalPart (U X H : ComplexMat m) := (U-X)ᵀ * H * std m ℂ - Hᵀ * X * std m ℂ
def symPart (B : ComplexMat m) := B + Bᵀ
def linMat (U X H : ComplexMat m) := altPart X H + symPart (normalPart U X H)
def secondPart (H : ComplexMat m) :=
  Hᵀ * std m ℂ * H - symPart (Hᵀ * H * std m ℂ)

theorem lin_add (U X H K : ComplexMat m) :
    linMat U X (H+K) = linMat U X H + linMat U X K := by
  simp only [linMat,altPart,symPart,normalPart,transpose_add,transpose_sub,
    Matrix.mul_add,Matrix.add_mul]
  abel

theorem lin_smul (U X H : ComplexMat m) (c : ℂ) :
    linMat U X (c • H) = c • linMat U X H := by
  simp only [linMat,altPart,symPart,normalPart,transpose_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_sub,smul_add,transpose_sub]

theorem expand_full (U X H : ComplexMat m) (t : ℂ) :
    fullSystem (flat U) (flat X + t • flat H) =
      fullSystem (flat U) (flat X) + t • flat (linMat U X H) + t^2 • flat (secondPart H) := by
  let F (Z : ComplexMat m) := Zᵀ * std m ℂ * Z - std m ℂ + symPart (residual U Z)
  suffices F (X+t • H) = F X + t • linMat U X H + t^2 • secondPart H from
    congrArg flat this
  simp only [F,linMat,altPart,normalPart,symPart,secondPart,residual,sub_add_eq_sub_sub,
    Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,transpose_add,transpose_sub,
    transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_sub,smul_smul,pow_two]
  abel

theorem full_derivative (U X H : ComplexMat m) :
    HasDerivAt (fun t : ℂ => fullSystem (flat U) (flat X + t • flat H))
      (flat (linMat U X H)) 0 := by
  simp only [expand_full]
  simpa only [Nat.reduceSub, pow_one, mul_zero, zero_smul,add_zero] using!
    (line_deriv (fullSystem (flat U) (flat X)) (flat (linMat U X H))).add
      ((hasDerivAt_pow 2 (0 : ℂ)).smul_const (flat (secondPart H)))

theorem deriv_alt (sp : Sp X) (D : Derivation ℚ ℂ ℂ) :
    altPart X (md D X) = 0 := by
  have h := congrArg (md D) (show Xᵀ * std m ℂ * X = _ from sp)
  rw [md_mul,md_mul,md_std,mul_zero,add_zero] at h
  exact h

theorem deriv_residual (U X : ComplexMat m) (D : Derivation ℚ ℂ ℂ) :
    md D (residual U X) = (md D U)ᵀ * X * std m ℂ + normalPart U X (md D X) := by
  have e : md D (U-X)ᵀ = (md D U)ᵀ - (md D X)ᵀ := by
    ext i j
    simp only [md,Matrix.map_apply,transpose_apply,Matrix.sub_apply,map_sub]
  rw [residual,md_mul,md_mul,md_std,e,mul_zero,add_zero,Matrix.sub_mul,
    Matrix.add_mul,Matrix.sub_mul,normalPart]
  abel

theorem deriv_skew (R : ComplexMat m) (D : Derivation ℚ ℂ ℂ) (s : skew R) :
    symPart (md D R) = 0 := by
  have e : (md D R)ᵀ = md D Rᵀ := rfl
  rw [symPart,e,show Rᵀ = -R from s]
  ext i j
  simp only [md,Matrix.map_apply,Matrix.add_apply,Matrix.neg_apply,map_neg,
    add_neg_cancel,Matrix.zero_apply]

theorem free_sym {u : Coords m} (free : freeData u) (c : critical (matrixOf u) X)
    (S : ComplexMat m) : ∃ K, linMat (matrixOf u) X K = symPart S := by
  obtain ⟨sp,sk⟩ := polynomial_system.mp c
  obtain ⟨D,hD⟩ := free (flat (S * Xᵀ * std m ℂ)ᵀ)
  have data : md D (matrixOf u) = (S * Xᵀ * std m ℂ)ᵀ := by
    ext i j
    exact hD (i,j)
  have e : (md D (matrixOf u))ᵀ * X * std m ℂ = -S := by
    rw [data,transpose_transpose,Matrix.mul_assoc S,Matrix.mul_assoc S,
      show Xᵀ * std m ℂ * X = _ from sp,Matrix.mul_assoc,std_square,mul_neg,mul_one]
  have h := deriv_skew _ D sk
  rw [deriv_residual,e,symPart,transpose_add,transpose_neg] at h
  refine ⟨md D X,?_⟩
  rw [linMat,deriv_alt sp,zero_add,symPart,symPart]
  apply sub_eq_zero.mp
  convert h using 1
  abel

theorem alt_of_sp (sp : Sp X) (Y : ComplexMat m) :
    altPart X (-(X * std m ℂ * Y)) = Y - Yᵀ := by
  let H := -(X * std m ℂ * Y)
  have e : Xᵀ * std m ℂ * H = Y := by
    rw [show H = _ from rfl,mul_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,
      show Xᵀ * std m ℂ * X = _ from sp,std_square,neg_mul,one_mul,neg_neg]
  have h := congrArg Matrix.transpose e
  rw [transpose_mul,transpose_mul,transpose_transpose,std_transpose,neg_mul,
    mul_neg,← Matrix.mul_assoc] at h
  change altPart X H = _
  rw [altPart,e,← h]
  abel

theorem free_surj {u : Coords m} (free : freeData u) (c : critical (matrixOf u) X) :
    Function.Surjective (linMat (matrixOf u) X) := by
  intro Y
  let H := -(X * std m ℂ * Y)
  obtain ⟨K,h⟩ := free_sym free c (Yᵀ - normalPart (matrixOf u) X H)
  have e : linMat (matrixOf u) X (H+K) = Y+Y := by
    rw [lin_add,h,linMat,show altPart X H = Y-Yᵀ from alt_of_sp c.1 Y,
      symPart,symPart,transpose_sub,transpose_transpose]
    abel
  refine ⟨(2:ℂ)⁻¹ • (H+K),?_⟩
  rw [lin_smul,e,← two_smul ℂ Y, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem regular_of_surj {u x : Coords m}
    (s : Function.Surjective (linMat (matrixOf u) (matrixOf x))) :
    RegularAt (fullSystem u) x := by
  intro y
  obtain ⟨H,h⟩ := s (matrixOf y)
  refine ⟨flat H,?_⟩
  have a := full_derivative (matrixOf u) (matrixOf x) H
  rwa [h] at a

theorem free_regular {u : Coords m} (free : freeData u) (x : Coords m)
    (h : fullSystem u x = 0) : RegularAt (fullSystem u) x :=
  regular_of_surj (free_surj free ((full_zero _ _).mp h))

end SP03
end
