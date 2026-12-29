module

public import FR11.GeneralThree

/-!
# A normalized four-dimensional stability identity

Squared energy is measured against Frobenius distance after lifting.  The
ambient contraction is proved on the entire space of Hermitian matrices.
-/

@[expose] public section

noncomputable section

open Matrix Complex
open scoped ComplexConjugate

namespace FR11.Stability

open Pauli

variable {d m : ℕ}

/-- Square of the Frobenius norm, independent of the matrix norm instance. -/
def frob (X : Mat d) : ℝ := ∑ i, ∑ j, normSq (X i j)

/-- Squared Euclidean norm of the measurement output on a matrix. -/
def energy (A : Family ℂ d m) (X : Mat d) : ℝ :=
  ∑ j, normSq (trace (A j * X))

/-- The measurement operator has norm at most one on the Hermitian subspace. -/
def Contractive (A : Family ℂ d m) : Prop :=
  ∀ X : Mat d, X.IsHermitian → energy A X ≤ frob X

/-- A lower bound for the squared gain on the exact difference cone. -/
def Stable (A : Family ℂ d m) (c : ℝ) : Prop :=
  ∀ X ∈ differenceCone ℂ d, c * frob X ≤ energy A X

theorem energy_difference (A : Family ℂ d m) (x y : Fin d → ℂ) :
    energy A (lift x - lift y) = ∑ j, normSq (quad A x j - quad A y j) := by
  change (∑ j, normSq (linearMeasurement A (lift x - lift y) j)) = _
  rw [map_sub, linearMeasurement_lift, linearMeasurement_lift]
  rfl

theorem star_entry {X : Mat d} (h : X.IsHermitian) (i j : Fin d) :
    X j i = conj (X i j) := (h.apply j i).symm

theorem real_entry {X : Mat d} (h : X.IsHermitian) (i : Fin d) :
    ((X i i).re : ℂ) = X i i := Complex.conj_eq_iff_re.mp (h.apply i i)

theorem im_diag {X : Mat d} (h : X.IsHermitian) (i : Fin d) :
    (X i i).im = 0 := Complex.conj_eq_iff_im.mp (h.apply i i)

theorem frob_trace {X : Mat d} (h : X.IsHermitian) : frob X = (trace (X * X)).re := by
  simp only [frob, trace, diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [star_entry h i j, mul_conj, ofReal_re]

theorem frob_eq_zero {X : Mat d} : frob X = 0 ↔ X = 0 := by
  simp only [frob, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => normSq_nonneg (X i j))),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => normSq_nonneg _),
    normSq_eq_zero, Finset.mem_univ, forall_true_left]
  exact ⟨fun h => Matrix.ext h, fun h i j => by rw [h]; rfl⟩

/-- Scaled Pauli construction. The first six rows have original squared
Frobenius norm two. The last four have original squared norm four. -/
def scale (j : Fin 10) : ℝ := if j.val < 6 then Real.sqrt 2 / 2 else 1 / 2

def normalized : Family ℂ 4 10 := fun j => scale j • four j

theorem normalized_hermitian (j : Fin 10) : (normalized j).IsHermitian :=
  (four_hermitian j).smul (IsSelfAdjoint.all _)

theorem scale_sq (j : Fin 10) :
    scale j * scale j = if j.val < 6 then (1 : ℝ) / 2 else 1 / 4 := by
  unfold scale
  split
  · nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · norm_num

theorem weighted (X : Mat 4) (j : Fin 10) :
    normSq (trace (normalized j * X)) =
      (if j.val < 6 then (1 : ℝ) / 2 else 1 / 4) * normSq (trace (four j * X)) := by
  rw [normalized, Matrix.smul_mul, trace_smul, Complex.real_smul,
    normSq_mul, normSq_ofReal, scale_sq]

theorem sum_ten (f : Fin 10 → ℝ) :
    ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num
  ring

theorem energy_expand (X : Mat 4) :
    energy normalized X =
      (normSq (X 0 0 - X 1 1) + normSq (X 0 1 + X 1 0) +
       normSq (-I * X 0 1 + I * X 1 0) +
       normSq (X 2 2 - X 3 3) + normSq (X 2 3 + X 3 2) +
       normSq (-I * X 2 3 + I * X 3 2)) / 2 +
      (normSq (X 0 2 + X 2 0 - (X 3 1 + X 1 3)) +
       normSq (-I * X 0 2 + I * X 2 0 - (-I * X 3 1 + I * X 1 3)) +
       normSq (X 0 3 + X 3 0 + (X 2 1 + X 1 2)) +
       normSq (-I * X 0 3 + I * X 3 0 + (-I * X 2 1 + I * X 1 2))) / 4 := by
  rw [energy, sum_ten]
  simp only [weighted]
  norm_num [four, sub_mul, add_mul, trace_sub, trace_add]
  ring

theorem energy_formula {X : Mat 4} (h : X.IsHermitian) :
    energy normalized X =
      ((X 0 0).re - (X 1 1).re)^2 / 2 + 2 * normSq (X 0 1) +
      ((X 2 2).re - (X 3 3).re)^2 / 2 + 2 * normSq (X 2 3) +
      normSq (X 0 2 - conj (X 1 3)) + normSq (X 0 3 + conj (X 1 2)) := by
  rw [energy_expand, star_entry h 0 1, star_entry h 0 2, star_entry h 0 3,
    star_entry h 1 2, star_entry h 1 3, star_entry h 2 3]
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
    conj_re, conj_im, neg_re, neg_im, I_re, I_im, im_diag h]
  ring

theorem frob_formula {X : Mat 4} (h : X.IsHermitian) :
    frob X = (X 0 0).re^2 + (X 1 1).re^2 + (X 2 2).re^2 + (X 3 3).re^2 +
      2 * (normSq (X 0 1) + normSq (X 2 3) + normSq (X 0 2) +
           normSq (X 0 3) + normSq (X 1 2) + normSq (X 1 3)) := by
  have he (i : Fin 4) : normSq (X i i) = (X i i).re^2 := by
    rw [normSq_apply, im_diag h, zero_mul, add_zero, sq]
  simp only [frob, Fin.sum_univ_four, he]
  rw [star_entry h 0 1, star_entry h 0 2, star_entry h 0 3,
    star_entry h 1 2, star_entry h 1 3, star_entry h 2 3]
  simp only [normSq_conj]
  ring

theorem residual {X : Mat 4} (h : X.IsHermitian) :
    frob X - energy normalized X =
      ((X 0 0).re + (X 1 1).re)^2 / 2 + ((X 2 2).re + (X 3 3).re)^2 / 2 +
      normSq (X 0 2 + conj (X 1 3)) + normSq (X 0 3 - conj (X 1 2)) := by
  rw [energy_formula h, frob_formula h]
  simp only [normSq_sub, normSq_add, normSq_conj, starRingEnd_self_apply]
  ring

theorem normalized_contractive : Contractive normalized := by
  intro X h
  rw [← sub_nonneg, residual h]
  exact add_nonneg (add_nonneg
    (add_nonneg (by positivity) (by positivity)) (normSq_nonneg _)) (normSq_nonneg _)

/-- An alternating form on the two Pauli blocks. -/
def skew (x y : Fin 4 → ℂ) : ℂ :=
  (x 0 * y 1 - x 1 * y 0) + (x 2 * y 3 - x 3 * y 2)

theorem gap_formula {X : Mat 4} (h : X.IsHermitian) :
    energy normalized X - frob X / 2 =
      -(X 0 0 * X 1 1 - X 0 1 * X 1 0).re -
       (X 2 2 * X 3 3 - X 2 3 * X 3 2).re -
        2 * (X 0 2 * X 1 3 - X 0 3 * X 1 2).re := by
  rw [energy_formula h, frob_formula h, star_entry h 0 1, star_entry h 2 3]
  simp only [normSq_sub, normSq_add, normSq_conj, starRingEnd_self_apply,
    mul_conj, sub_re, ofReal_re]
  simp only [mul_re, im_diag h]
  ring

/-- Sharp identity, including zero signals. -/
theorem normalized_identity (x y : Fin 4 → ℂ) :
    energy normalized (lift x - lift y) =
      frob (lift x - lift y) / 2 + normSq (skew x y) := by
  rw [add_comm _ (normSq (skew x y)), ← sub_eq_iff_eq_add, gap_formula
    ((lift_hermitian x).sub (lift_hermitian y)), minor x y 0 1 0 1,
    minor x y 2 3 2 3, minor x y 0 1 2 3, skew, normSq_add]
  simp only [neg_mul, mul_conj, neg_re, ofReal_re]
  ring

theorem normalized_stable : Stable normalized (1 / 2) := by
  rintro X ⟨x,y,rfl⟩
  rw [normalized_identity]
  linarith [normSq_nonneg (skew x y)]

theorem normalized_retrieves : Retrieves normalized := by
  intro x y he
  have h : energy normalized (lift x - lift y) = 0 := by
    rw [energy_difference, he]
    simp
  have hn := normalized_stable (lift x - lift y) ⟨x,y,rfl⟩
  have hp : 0 ≤ frob (lift x - lift y) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => normSq_nonneg _))
  exact lift_eq_iff_phase.mp (sub_eq_zero.mp (frob_eq_zero.mp (by linarith)))

theorem row_orthonormal (i j : Fin 10) :
    trace (normalized i * normalized j) = if i = j then 1 else 0 := by
  have products : trace (four i * four j) =
      if i = j then (if i.val < 6 then (2 : ℂ) else 4) else 0 := by
    fin_cases i <;> fin_cases j <;>
      norm_num [four, sub_mul, add_mul, trace_sub, trace_add,
        trace_single_mul, smul_eq_mul, pair, diagAt, Matrix.single_apply]
  rw [normalized, normalized, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, trace_smul, products]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, ite_eq_left rfl, smul_smul, scale_sq]
    split <;> norm_num [Complex.real_smul]
  · simp [h]

end FR11.Stability
