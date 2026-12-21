module
public import SP03.Degree
public import SP03.Reduction

/-! Exclusion of singular multipliers. Scaling the normal displacement
infinitesimally fixes the critical matrix. Differentiating a maximal
generalized zero eigenspace then forces the denominator to be invertible. -/
@[expose] public section
noncomputable section
namespace SP03
open Matrix Module
variable {m : ℕ} {U X K A : ComplexMat m}

def linOp (U X : ComplexMat m) : End ℂ (ComplexMat m) where
  toFun := linMat U X
  map_add' := lin_add U X
  map_smul' := fun c H => lin_smul U X H c

theorem free_bijective {u : Coords m} (f : freeData u) (c : critical (matrixOf u) X) :
    Function.Bijective (linOp (matrixOf u) X) := by
  have s : Function.Surjective (linOp (matrixOf u) X) := free_surj f c
  exact ⟨End.injective_of_surjective ℂ _ s,s⟩

theorem scale_normal {u : Coords m} (f : freeData u)
    (sp : Sp X) (sk : skew K) (e : matrixOf u = X + std m ℂ * X * K) :
    ∃ D : Derivation ℚ ℂ ℂ, md D K = K := by
  have r := multiplier_extract sp e sk
  have s : skew (residual (matrixOf u) X) := by
    rw [r,skew,transpose_neg,show Kᵀ = _ from sk]
  have c := polynomial_system.mpr ⟨sp,s⟩
  obtain ⟨D,hd⟩ := f (flat (matrixOf u - X))
  have h : md D (matrixOf u) = matrixOf u - X := by ext i j; exact hd (i,j)
  have a := deriv_skew _ D s
  rw [deriv_residual,h,← residual,symPart,transpose_add,
    show (residual (matrixOf u) X)ᵀ = _ from s] at a
  have dx : md D X = 0 := by
    apply (free_bijective f c).1
    rw [map_zero]
    change linMat _ _ _ = 0
    rw [linMat,deriv_alt sp,zero_add,symPart]
    convert a using 1
    abel
  have dr := deriv_residual (matrixOf u) X D
  rw [h,← residual,r,dx,normalPart,Matrix.mul_zero,Matrix.zero_mul,transpose_zero,
    Matrix.zero_mul,Matrix.zero_mul,sub_zero,add_zero] at dr
  refine ⟨D,neg_injective ?_⟩
  exact (Matrix.map_neg D (map_neg D) K).symm.trans dr

theorem md_powers (D : Derivation ℚ ℂ ℂ) (co : md D A * A = A * md D A) (n : ℕ) :
    md D (A^(n+1)) = ((n:ℂ)+1) • (A^n * md D A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1),md_mul,ih,Matrix.smul_mul,Matrix.mul_assoc,co,
      ← Matrix.mul_assoc,← pow_succ,Nat.cast_succ]
    simp only [add_smul,one_smul]

theorem nil_bound (A : ComplexMat m) :
    ∃ k : ℕ, ∀ (B : ComplexMat m) (n : ℕ), A^n * B = 0 → A^k * B = 0 := by
  let L := LinearMap.mulLeft ℂ A
  have p (B : ComplexMat m) (n : ℕ) : (L ^ n) B = A^n * B := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,pow_succ',Matrix.mul_assoc]
      rfl
  refine ⟨finrank ℂ (ComplexMat m),fun B n h => ?_⟩
  rw [← p] at h ⊢
  exact End.ker_pow_le_ker_pow_finrank L n h

theorem denominator_unit (D : Derivation ℚ ℂ ℂ)
    (da : md D A = (2:ℂ) • (A-1)) : IsUnit A := by
  have co : md D A * A = A * md D A := by
    rw [da,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.mul_one,Matrix.one_mul]
  obtain ⟨k,h⟩ := nil_bound A
  have done : ∀ (B : ComplexMat m) (n : ℕ), A^n * B = 0 → B = 0 := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      apply ih
      intro B n hb
      have x := h B n hb
      have eq := congrArg (md D) x
      rw [md_mul, md_powers D co,da,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
        Matrix.mul_sub,Matrix.mul_one,← pow_succ,Matrix.sub_mul,x,zero_sub,
        show md D (0 : ComplexMat m) = 0 from Matrix.map_zero D (map_zero D)] at eq
      have dx : A^(k+1) * md D B = 0 := by
        apply h _ (k+2)
        have t := congrArg (A * ·) eq
        rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_neg,← Matrix.mul_assoc,
          ← pow_succ',x,neg_zero,smul_zero,smul_zero,zero_add,← Matrix.mul_assoc,
          ← pow_succ',Matrix.mul_zero] at t
        exact t
      rw [dx,add_zero,smul_eq_zero,smul_eq_zero,neg_eq_zero] at eq
      exact (eq.resolve_left (by exact_mod_cast Nat.succ_ne_zero k)).resolve_left (by norm_num)
  have inj : Function.Injective (LinearMap.mulLeft ℂ A) := by
    rw [injective_iff_map_eq_zero]
    exact fun B e => done B 1 (by rw [pow_one]; exact e)
  exact isUnit_iff_exists_inv.mpr (LinearMap.surjective_of_injective inj 1)

theorem free_denom {u : Coords m} (f : freeData u)
    (sp : Sp X) (sk : skew K) (e : matrixOf u = X + std m ℂ * X * K) :
    IsUnit (denom K).det := by
  obtain ⟨D,hd⟩ := scale_normal f sp sk e
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply denominator_unit D
  have one : md D (1 : ComplexMat m) = 0 := by
    ext i j
    simp [md,Matrix.one_apply,apply_ite D]
  rw [denom,show md D (1 + K * K) = md D 1 + md D (K*K) from
    Matrix.map_add D (map_add D) _ _,one,zero_add,md_mul,hd,two_smul,add_sub_cancel_left]

end SP03
end
