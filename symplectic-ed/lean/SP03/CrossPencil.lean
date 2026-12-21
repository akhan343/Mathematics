module
public import SP03.Mixed
public import SP03.CentralBlocks

/-! A differential test for the Hessian between two blocks.
Only one block has to move in an invertible normal direction. -/
@[expose] public section
noncomputable section
namespace SP03.Matching
open Matrix
variable {m n : ℕ}

open Module

theorem commutator {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (L : End ℂ E) (δ : E →+ E) (h : ∀ A, δ (L A) = L (δ A) + A) :
    Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro A a
  by_contra ne
  have step : ∀ k : ℕ, ∃ B, (L^(k+1)) B = 0 ∧ (L^k) B ≠ 0 ∧ L (δ B) = -((k+1) • B) := by
    intro k
    induction k with
    | zero =>
      have u := h A
      rw [a,map_zero] at u
      exact ⟨A,by simpa using a,by simpa,by simpa using eq_neg_of_add_eq_zero_left u.symm⟩
    | succ k ih =>
      obtain ⟨B,hi,lo,r⟩ := ih
      refine ⟨δ B,?_,?_,?_⟩
      · rw [pow_succ,mul_apply_eq_comp,r,map_neg,map_nsmul,hi,smul_zero,neg_zero]
      · rw [pow_succ,mul_apply_eq_comp,r,map_neg,map_nsmul,neg_ne_zero,← Nat.cast_smul_eq_nsmul ℂ]
        exact smul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) lo
      · have u := h (δ B)
        rw [r,map_neg,map_nsmul] at u
        rw [eq_sub_of_add_eq u.symm,add_smul (k+1) 1,one_smul]
        abel
  obtain ⟨B,hi,lo,_⟩ := step (finrank ℂ E)
  exact lo (End.ker_pow_le_ker_pow_finrank L _ hi)

abbrev Rect (m n : ℕ) := Matrix (Idx m) (Idx n) ℂ
def diff (D : Derivation ℚ ℂ ℂ) : Rect m n →+ Rect m n where
  toFun A := A.map D
  map_zero' := Matrix.map_zero D (map_zero D)
  map_add' := Matrix.map_add D (map_add D)

theorem diff_mul {k : ℕ} (D : Derivation ℚ ℂ ℂ) (A : Rect m k) (B : Rect k n) :
    diff D (A*B) = diff D A * B + A * diff D B := by
  ext i j
  simp only [diff,AddMonoidHom.coe_mk,ZeroHom.coe_mk, Matrix.map_apply, Matrix.mul_apply,
    map_sum, Derivation.leibniz, Matrix.add_apply, smul_eq_mul, Finset.sum_add_distrib]
  simp only [add_comm, _root_.mul_comm]

theorem diff_tr (D : Derivation ℚ ℂ ℂ) (A : Rect m n) :
    diff D Aᵀ = (diff D A)ᵀ := rfl

theorem diff_std (D : Derivation ℚ ℂ ℂ) (m : ℕ) : diff D (std m ℂ) = 0 := md_std D

variable (U X : ComplexMat m) (V Y : ComplexMat n)
def opposite (X : ComplexMat m) (Y : ComplexMat n) (A : Rect m n) :=
  Y * std n ℂ * Aᵀ * std m ℂ * X

def border (U X : ComplexMat m) (V Y : ComplexMat n) (A : Rect m n) (B : Rect n m) :=
  ((U-X)ᵀ * A * std n ℂ - Bᵀ * Y * std n ℂ) +
    ((V-Y)ᵀ * B * std m ℂ - Aᵀ * X * std m ℂ)ᵀ

def crossOp (K : ComplexMat m) : End ℂ (Rect m n) where
  toFun A := -(K * border U X V Y A (opposite X Y A) * std n ℂ)
  map_add' A B := by
    simp only [opposite,border,transpose_add,Matrix.add_mul,Matrix.mul_add,transpose_sub,Matrix.mul_sub,Matrix.sub_mul]
    abel
  map_smul' c A := by
    simp only [opposite,border,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
      ← smul_sub,← smul_add,smul_neg]
    rfl

theorem cross_injective (D : Derivation ℚ ℂ ℂ) (K : ComplexMat m)
    (w : K * (md D U)ᵀ = 1) (k : md D K=0) (x : md D X=0)
    (v : md D V=0) (y : md D Y=0) :
    Function.Injective (crossOp U X V Y K) := by
  apply commutator _ (diff D)
  intro A
  change diff D (-(K * border U X V Y A (opposite X Y A) * std n ℂ)) =
    -(K * border U X V Y (diff D A) (opposite X Y (diff D A)) * std n ℂ) + A
  change diff D K=0 at k
  change diff D X=0 at x
  change diff D V=0 at v
  change diff D Y=0 at y
  change K * (diff D U)ᵀ = 1 at w
  have b : diff D (border U X V Y A (opposite X Y A)) =
      (diff D U)ᵀ * A * std n ℂ + border U X V Y (diff D A) (opposite X Y (diff D A)) := by
    simp only [opposite,border,map_add,map_sub,diff_tr,diff_mul,diff_std,v,x,y,
      Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,sub_zero,transpose_zero,Matrix.add_mul]
    abel
  rw [map_neg,diff_mul,diff_mul,k,diff_std,Matrix.zero_mul,Matrix.mul_zero,
    zero_add,add_zero,b,Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc K,
    ← Matrix.mul_assoc K,w,Matrix.one_mul,Matrix.mul_assoc A,std_square,Matrix.mul_neg,Matrix.mul_one]
  abel

end SP03.Matching
