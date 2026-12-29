module

public import FR11.GeneralThree

/-!
# Real polynomial multiplication and exact small dimensions

A real-linear input and output conversion gives both ordinary real
convolution and the even-dimensional complex convolution construction.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace FR11

namespace Convolution

variable {𝕜 : Type*} [RCLike 𝕜] {d m n : ℕ}

def polynomial (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    (Fin n → 𝕜) →ₗ[ℝ] 𝕜[X] :=
  (((degreeLT 𝕜 n).subtype).comp (degreeLTEquiv 𝕜 n).symm.toLinearMap).restrictScalars ℝ

theorem polynomial_injective : Function.Injective (polynomial 𝕜 n) := by
  exact Subtype.val_injective.comp (degreeLTEquiv 𝕜 n).symm.injective

theorem polynomial_degree {x : Fin n → 𝕜} (hx : x ≠ 0) :
    (polynomial 𝕜 n x).natDegree < n := by
  have hd : (polynomial 𝕜 n x).degree < (n : ℕ) :=
    mem_degreeLT.mp ((degreeLTEquiv 𝕜 n).symm x).property
  exact (natDegree_lt_iff_degree_lt (fun he =>
    hx (polynomial_injective (he.trans (map_zero _).symm)))).mpr hd

def coefficients (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    𝕜[X] →ₗ[ℝ] Fin (2*n-1) → 𝕜 where
  toFun P i := P.coeff i.val
  map_add' P Q := by funext i; simp
  map_smul' r P := by funext i; simp

theorem nonsingular {x y : Fin n → 𝕜}
    (h : coefficients 𝕜 n (polynomial 𝕜 n x * polynomial 𝕜 n y) = 0) :
    x = 0 ∨ y = 0 := by
  by_contra! he
  let P := polynomial 𝕜 n x * polynomial 𝕜 n y
  have hp : P ≠ 0 := mul_ne_zero
    (fun hz => he.1 (polynomial_injective (hz.trans (map_zero _).symm)))
    (fun hz => he.2 (polynomial_injective (hz.trans (map_zero _).symm)))
  have hb : P.natDegree < 2*n-1 :=
    lt_of_le_of_lt natDegree_mul_le (by
      have hx := polynomial_degree he.1
      have hy := polynomial_degree he.2
      omega)
  have hz : P.coeff P.natDegree = 0 := congrFun h ⟨_,hb⟩
  exact leadingCoeff_ne_zero.mpr hp (coeff_natDegree.symm.trans hz)

def product (input : (Fin d → ℝ) →ₗ[ℝ] Fin n → 𝕜)
    (output : (Fin (2*n-1) → 𝕜) →ₗ[ℝ] Fin m → ℝ) (x y : Fin d → ℝ) :=
  output (coefficients 𝕜 n (polynomial 𝕜 n (input x) * polynomial 𝕜 n (input y)))

theorem feasible {input : (Fin d → ℝ) →ₗ[ℝ] Fin n → 𝕜}
    {output : (Fin (2*n-1) → 𝕜) →ₗ[ℝ] Fin m → ℝ}
    (hi : Function.Injective input) (ho : Function.Injective output) :
    Feasible ℝ d m := by
  apply feasible_of_bilinear (B := product input output)
  · intro x y
    rw [product, product, mul_comm (polynomial 𝕜 n (input x))]
  · intro x y z
    simp [product, add_mul]
  · intro r x y
    simp [product]
  · intro x y h
    exact (nonsingular (ho (h.trans (map_zero output).symm))).imp
      (fun he => hi (he.trans (map_zero _).symm)) (fun he => hi (he.trans (map_zero _).symm))

def pack (n : ℕ) : (Fin (n+n) → ℝ) →ₗ[ℝ] Fin n → ℂ where
  toFun x i := x (i.castAdd n) + (x (i.natAdd n) : ℂ) * Complex.I
  map_add' x y := by funext i; simp; ring
  map_smul' r x := by funext i; simp [Complex.real_smul]; ring

def unpack (n : ℕ) : (Fin n → ℂ) →ₗ[ℝ] Fin (n+n) → ℝ where
  toFun z := Fin.append (fun i => (z i).re) (fun i => (z i).im)
  map_add' z w := by funext i; cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
  map_smul' r z := by funext i; cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]

theorem pack_injective : Function.Injective (pack n) := by
  have h (x : Fin (n+n) → ℝ) : unpack n (pack n x) = x := by
    funext i
    cases i using Fin.addCases <;> simp [pack,unpack,-Fin.natAdd_eq_addNat]
  exact Function.LeftInverse.injective (f := pack n) (g := unpack n) h

theorem unpack_injective : Function.Injective (unpack n) := by
  have h (z : Fin n → ℂ) : pack n (unpack n z) = z := by
    funext i
    simp [pack,unpack,-Fin.natAdd_eq_addNat]
  exact Function.LeftInverse.injective (f := unpack n) (g := pack n) h

theorem real_feasible (d : ℕ) : Feasible ℝ d (2*d-1) :=
  feasible (n := d) (𝕜 := ℝ) (input := LinearMap.id) (output := LinearMap.id)
    Function.injective_id Function.injective_id

theorem even_feasible (n : ℕ) : Feasible ℝ (n+n) (2*(n+n)-2) := by
  rw [show 2*(n+n)-2 = (2*n-1)+(2*n-1) by omega]
  exact feasible pack_injective unpack_injective

end Convolution

theorem real_upper (d : ℕ) : minimum ℝ d ≤ 2*d-1 :=
  minimum_le (Convolution.real_feasible d)

theorem real_even_upper {d : ℕ} (hd : Even d) : minimum ℝ d ≤ 2*d-2 := by
  obtain ⟨n,rfl⟩ := hd
  exact minimum_le (Convolution.even_feasible n)

theorem real_one : minimum ℝ 1 = 1 :=
  (real_upper 1).antisymm lower_real

theorem complex_one : minimum ℂ 1 = 1 :=
  (minimum_le (feasible_square (d := 1))).antisymm (lower_complex (d := 1))

theorem real_two : minimum ℝ 2 = 2 :=
  (real_even_upper (by decide : Even 2)).antisymm lower_real

theorem real_three : minimum ℝ 3 = 5 :=
  (real_upper 3).antisymm Three.real_three_lower

end FR11
