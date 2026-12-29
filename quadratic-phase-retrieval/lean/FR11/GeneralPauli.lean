module

public import FR11.General
public import Mathlib.Tactic.FinCases

/-!
# Pauli blocks and a quaternionic cross block

We work directly in the difference cone. The determinant of every two-by-two
principal minor there is nonpositive. The off-diagonal block in dimension
four has determinant zero once a principal Pauli block is killed.
-/

@[expose] public section

noncomputable section

open Matrix Complex
open scoped ComplexConjugate

namespace FR11.Pauli

variable {d m : ℕ}

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Matrix of the squared modulus at one index. -/
def diagAt (i : Fin d) : Mat d := Matrix.single i i 1

/-- A Hermitian matrix sensing twice the real part of `c xᵢ conj(xⱼ)`. -/
def pair (c : ℂ) (i j : Fin d) : Mat d :=
  let E := Matrix.single j i c
  E + Eᴴ

@[simp] theorem diagAt_hermitian (i : Fin d) : (diagAt i).IsHermitian := by
  simp [diagAt, IsHermitian]

@[simp] theorem pair_hermitian (c : ℂ) (i j : Fin d) : (pair c i j).IsHermitian :=
  isHermitian_add_transpose_self _

@[simp] theorem trace_diagAt (i : Fin d) (X : Mat d) : trace (diagAt i * X) = X i i := by
  rw [diagAt, trace_single_mul, one_smul]

@[simp] theorem trace_pair_re (i j : Fin d) (X : Mat d) :
    trace (pair 1 i j * X) = X i j + X j i := by
  simp only [pair, add_mul, trace_add, conjTranspose_single, star_one, trace_single_mul,
    one_smul]

@[simp] theorem trace_pair_im (i j : Fin d) (X : Mat d) :
    trace (pair (-I) i j * X) = -I * X i j + I * X j i := by
  simp only [pair, add_mul, trace_add, conjTranspose_single, star_neg, Complex.star_def,
    conj_I, neg_neg, trace_single_mul, smul_eq_mul]

theorem recover_pair {a b : ℂ} (hr : a + b = 0) (hi : -I * a + I * b = 0) :
    a = 0 := by
  have h : I * (b - a) = 0 := by linear_combination hi
  have hab := (mul_eq_zero.mp h).resolve_left I_ne_zero
  linear_combination (hr - hab) / 2

theorem recover_at {X : Mat d} {i j : Fin d}
    (hr : trace (pair 1 i j * X) = 0) (hi : trace (pair (-I) i j * X) = 0) :
    X i j = 0 := by
  rw [trace_pair_re] at hr
  rw [trace_pair_im] at hi
  exact recover_pair hr hi

theorem zero_reverse {X : Mat d} (h : X.IsHermitian) {i j : Fin d}
    (he : X i j = 0) : X j i = 0 := by
  rw [← h.apply, he, star_zero]

/-- A two-by-two minor of a difference of two rank-one lifts. -/
theorem minor (x y : Fin d → ℂ) (i j k l : Fin d) :
    let H := lift x - lift y
    H i k * H j l - H i l * H j k =
      -(x i * y j - x j * y i) * conj (x k * y l - x l * y k) := by
  simp only [Matrix.sub_apply, lift_apply, Complex.star_def, map_sub, map_mul]
  ring

/-- On the difference cone, the three Pauli equations on two coordinates
annihilate the entire principal block and the two-coordinate exterior product. -/
theorem principal {x y : Fin d → ℂ} {i j : Fin d}
    (he : (lift x - lift y) i i = (lift x - lift y) j j)
    (hz : (lift x - lift y) i j = 0) :
    (lift x - lift y) i i = 0 ∧ (lift x - lift y) j j = 0 ∧
    x i * y j - x j * y i = 0 := by
  let r := normSq (x i) - normSq (y i)
  have hreal : (lift x - lift y) i i = (r : ℂ) := by
    simp only [r, Matrix.sub_apply, lift_apply, Complex.star_def, mul_conj, ofReal_sub]
  have hd := minor x y i j i j
  dsimp only at hd
  rw [← he, hreal, hz, zero_mul, sub_zero, neg_mul, mul_conj,
    ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_inj] at hd
  have hp := normSq_nonneg (x i * y j - x j * y i)
  have hr : r = 0 := by nlinarith
  have hw : x i * y j - x j * y i = 0 := normSq_eq_zero.mp (by nlinarith)
  rw [← he, hreal, hr, Complex.ofReal_zero]
  exact ⟨rfl, rfl, hw⟩

theorem principal_of_tests {x y : Fin d → ℂ} {i j : Fin d}
    (h₀ : trace ((diagAt i - diagAt j) * (lift x - lift y)) = 0)
    (h₁ : trace (pair 1 i j * (lift x - lift y)) = 0)
    (h₂ : trace (pair (-I) i j * (lift x - lift y)) = 0) :
    (lift x - lift y) i i = 0 ∧ (lift x - lift y) j j = 0 ∧
    (lift x - lift y) i j = 0 ∧ x i * y j - x j * y i = 0 := by
  rw [sub_mul, trace_sub, trace_diagAt, trace_diagAt, sub_eq_zero] at h₀
  have h := recover_at h₁ h₂
  obtain ⟨hi, hj, hw⟩ := principal h₀ h
  exact ⟨hi, hj, h, hw⟩

/-- A quaternionic block of determinant zero must vanish. -/
theorem cross_zero {X : Mat d} (h : X.IsHermitian) {i j k l : Fin d}
    (hd : X i k * X j l - X i l * X j k = 0)
    (ha : X i k - X l j = 0) (hb : X i l + X k j = 0) :
    X i k = 0 ∧ X i l = 0 ∧ X j k = 0 ∧ X j l = 0 := by
  have h1 := (sub_eq_zero.mp ha).symm
  have h2 : X k j = -X i l := by linear_combination hb
  have h3 : X j l = conj (X i k) := by rw [← h.apply j l, h1]; rfl
  have h4 : X j k = -conj (X i l) := by rw [← h.apply j k, h2, star_neg]; rfl
  rw [h3, h4, mul_neg, sub_neg_eq_add, mul_conj, mul_conj,
    ← Complex.ofReal_add, Complex.ofReal_eq_zero] at hd
  obtain ⟨hs, ht⟩ := (add_eq_zero_iff_of_nonneg (normSq_nonneg _) (normSq_nonneg _)).mp hd
  have hs' := normSq_eq_zero.mp hs
  have ht' := normSq_eq_zero.mp ht
  simp [h3, h4, hs', ht']

theorem cross_of_tests {X : Mat d} (h : X.IsHermitian) {i j k l : Fin d}
    (hd : X i k * X j l - X i l * X j k = 0)
    (h₀ : trace ((pair 1 i k - pair 1 l j) * X) = 0)
    (h₁ : trace ((pair (-I) i k - pair (-I) l j) * X) = 0)
    (h₂ : trace ((pair 1 i l + pair 1 k j) * X) = 0)
    (h₃ : trace ((pair (-I) i l + pair (-I) k j) * X) = 0) :
    X i k = 0 ∧ X i l = 0 ∧ X j k = 0 ∧ X j l = 0 := by
  simp only [sub_mul, add_mul, trace_sub, trace_add, trace_pair_re, trace_pair_im]
    at h₀ h₁ h₂ h₃
  apply cross_zero h hd
  · apply recover_pair (b := X k i - X j l)
    · linear_combination h₀
    · linear_combination h₁
  · apply recover_pair (b := X l i + X j k)
    · linear_combination h₂
    · linear_combination h₃

/-- The three Pauli matrices in the order `Z,X,Y` up to sign. -/
def two : Family ℂ 2 3 :=
  ![diagAt 0 - diagAt 1, pair 1 0 1, pair (-I) 0 1]

/-- Three Pauli tests, a squared modulus, and two complex cross terms. -/
def three : Family ℂ 3 8 :=
  ![diagAt 0 - diagAt 1, pair 1 0 1, pair (-I) 0 1, diagAt 2,
    pair 1 0 2, pair (-I) 0 2, pair 1 1 2, pair (-I) 1 2]

/-- Two Pauli blocks and four cross tests with Gaussian integer entries. -/
def four : Family ℂ 4 10 :=
  ![diagAt 0 - diagAt 1, pair 1 0 1, pair (-I) 0 1,
    diagAt 2 - diagAt 3, pair 1 2 3, pair (-I) 2 3,
    pair 1 0 2 - pair 1 3 1, pair (-I) 0 2 - pair (-I) 3 1,
    pair 1 0 3 + pair 1 2 1, pair (-I) 0 3 + pair (-I) 2 1]

theorem two_hermitian : ∀ j, (two j).IsHermitian := by
  intro j
  fin_cases j <;> simp [two, IsHermitian, diagAt, pair, add_comm]

theorem three_hermitian : ∀ j, (three j).IsHermitian := by
  intro j
  fin_cases j <;> simp [three, IsHermitian, diagAt, pair, add_comm]

theorem four_hermitian : ∀ j, (four j).IsHermitian := by
  intro j
  fin_cases j <;> simp [four, IsHermitian, diagAt, pair, add_comm]

theorem test_zero {A : Family ℂ d m} {x y : Fin d → ℂ}
    (he : quad A x = quad A y) (j : Fin m) :
    trace (A j * (lift x - lift y)) = 0 := by
  have h : linearMeasurement A (lift x - lift y) = 0 := by
    rw [map_sub, linearMeasurement_lift, linearMeasurement_lift, he, sub_self]
  exact congrFun h j

theorem two_retrieves : Retrieves two := by
  intro x y he
  have h := test_zero he
  have hh := (lift_hermitian x).sub (lift_hermitian y)
  obtain ⟨h00,h11,h01,_⟩ := principal_of_tests (i := 0) (j := 1) (x := x) (y := y)
    (h 0) (h 1) (h 2)
  have h10 := zero_reverse hh h01
  rw [← lift_eq_iff_phase, ← sub_eq_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact h00 | exact h11 | exact h01 | exact h10

theorem three_retrieves : Retrieves three := by
  intro x y he
  have h := test_zero he
  let X := lift x - lift y
  have hh : X.IsHermitian := (lift_hermitian x).sub (lift_hermitian y)
  obtain ⟨h00,h11,h01,_⟩ := principal_of_tests (i := 0) (j := 1) (x := x) (y := y)
    (h 0) (h 1) (h 2)
  have h22 : X 2 2 = 0 := (trace_diagAt 2 X).symm.trans (h 3)
  have h02 := recover_at (X := X) (i := 0) (j := 2) (h 4) (h 5)
  have h12 := recover_at (X := X) (i := 1) (j := 2) (h 6) (h 7)
  have h10 := zero_reverse hh h01
  have h20 := zero_reverse hh h02
  have h21 := zero_reverse hh h12
  rw [← lift_eq_iff_phase, ← sub_eq_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    first | exact h00 | exact h01 | exact h02 | exact h10 | exact h11 | exact h12
          | exact h20 | exact h21 | exact h22

theorem four_retrieves : Retrieves four := by
  intro x y he
  have h := test_zero he
  let X := lift x - lift y
  have hh : X.IsHermitian := (lift_hermitian x).sub (lift_hermitian y)
  obtain ⟨h00,h11,h01,hw⟩ := principal_of_tests (i := 0) (j := 1) (x := x) (y := y)
    (h 0) (h 1) (h 2)
  obtain ⟨h22,h33,h23,_⟩ := principal_of_tests (i := 2) (j := 3) (x := x) (y := y)
    (h 3) (h 4) (h 5)
  have hd : X 0 2 * X 1 3 - X 0 3 * X 1 2 = 0 := by
    rw [minor x y 0 1 2 3, hw, neg_zero, zero_mul]
  obtain ⟨h02,h03,h12,h13⟩ := cross_of_tests hh hd (h 6) (h 7) (h 8) (h 9)
  have h10 := zero_reverse hh h01
  have h20 := zero_reverse hh h02
  have h30 := zero_reverse hh h03
  have h21 := zero_reverse hh h12
  have h31 := zero_reverse hh h13
  have h32 := zero_reverse hh h23
  rw [← lift_eq_iff_phase, ← sub_eq_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    first | exact h00 | exact h01 | exact h02 | exact h03
          | exact h10 | exact h11 | exact h12 | exact h13
          | exact h20 | exact h21 | exact h22 | exact h23
          | exact h30 | exact h31 | exact h32 | exact h33

theorem complex_two : minimum ℂ 2 = 3 :=
  (minimum_le ⟨two, two_hermitian, two_retrieves⟩).antisymm (lower_complex (d := 2))

theorem complex_three_le : minimum ℂ 3 ≤ 8 :=
  minimum_le ⟨three, three_hermitian, three_retrieves⟩

theorem complex_four_le : minimum ℂ 4 ≤ 10 :=
  minimum_le ⟨four, four_hermitian, four_retrieves⟩

end FR11.Pauli
