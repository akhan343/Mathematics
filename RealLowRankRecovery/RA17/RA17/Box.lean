module

public import RA17.Recovery
public import Mathlib.Analysis.Real.Sqrt

/-!
# Compact polynomial test for real matrix recovery

The squared residual vanishes precisely at a unit kernel element of rank at most
`2*r`. Ordered embeddings count every minor, including all row and column orders.
-/

@[expose] public section

open Matrix

namespace RA17

variable {d m k r : ℕ}

def Box {ι : Type} (x : ι → ℝ) := ∀ i, |x i| ≤ 1

abbrev Entry (d : ℕ) := Fin d × Fin d
abbrev Probe (d m : ℕ) := Fin m × Entry d

def unflatten (a : Probe d m → ℝ) : Fin m → Mat d :=
  fun i => Matrix.of fun j k => a (i, j, k)

def matrixOf (x : Entry d → ℝ) : Mat d := Matrix.of fun i j => x (i, j)

theorem measure_scale (A : Fin m → Mat d) (t : ℝ) (X : Mat d) :
    measure (t • A) X = t • measure A X := by
  funext i
  simp only [measure_apply, Pi.smul_apply, transpose_smul, Matrix.smul_mul, trace_smul]

theorem scale_to_box {ι : Type} [Fintype ι] (x : ι → ℝ) : ∃ t : ℝ, t ≠ 0 ∧ Box (t • x) := by
  let b := ∑ i, |x i|
  have hb : 0 < 1 + b := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨(1 + b)⁻¹, (inv_pos.mpr hb).ne', fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hb), inv_mul_le_iff₀ hb, mul_one]
  exact (show |x i| ≤ b from Finset.single_le_sum (f := fun j => |x j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

/-- A common nonzero rescaling of the measurements preserves uniformity. -/
theorem achievable_box : Achievable d r m ↔
    ∃ a : Probe d m → ℝ, Box a ∧ Uniform r (unflatten a) := by
  constructor
  · rintro ⟨A, hA⟩
    let a : Probe d m → ℝ := fun p => A p.1 p.2.1 p.2.2
    obtain ⟨t, ht, hb⟩ := scale_to_box a
    refine ⟨t • a, hb, (uniform_iff _).mpr fun X hX h0 => (uniform_iff A).mp hA X hX ?_⟩
    change measure (t • A) X = 0 at h0
    rw [measure_scale, smul_eq_zero] at h0
    exact h0.resolve_left ht
  · rintro ⟨a, _, ha⟩
    exact ⟨_, ha⟩

theorem sumSquares_eq_zero {ι : Type} [Fintype ι] (x : ι → ℝ) :
    (∑ i, x i ^ 2) = 0 ↔ x = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [funext_iff]

theorem sumSquares_pos {ι : Type} [Fintype ι] (x : ι → ℝ) (hx : x ≠ 0) :
    0 < ∑ i, x i ^ 2 :=
  lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h =>
    hx ((sumSquares_eq_zero x).mp h.symm)

/-- Normalize a nonzero parameter vector to the Euclidean unit sphere. -/
theorem normalize_to_box {ι : Type} [Fintype ι] (x : ι → ℝ) (hx : x ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ Box (t • x) ∧ (∑ i, (t • x) i ^ 2) = 1 := by
  let b := ∑ i, x i ^ 2
  have hb : 0 < b := sumSquares_pos x hx
  let t := (Real.sqrt b)⁻¹
  have ht : t ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr hb)).ne'
  have hs : (∑ i, (t • x) i ^ 2) = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    change (Real.sqrt b)⁻¹ ^ 2 * b = 1
    rw [inv_pow, Real.sq_sqrt hb.le, inv_mul_cancel₀ hb.ne']
  refine ⟨t, ht, fun i => abs_le_of_sq_le_sq ?_ zero_le_one, hs⟩
  rw [one_pow, ← hs]
  exact Finset.single_le_sum (f := fun j => (t • x) j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

/-- Sum of squared minors with ordered row and column embeddings. -/
noncomputable def minorPower (k : ℕ) (X : Mat d) : ℝ :=
  ∑ I : Fin k ↪ Fin d, ∑ J : Fin k ↪ Fin d, (X.submatrix I J).det ^ 2

theorem minorPower_nonneg (k : ℕ) (X : Mat d) : 0 ≤ minorPower k X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem minorPower_eq_zero (X : Mat d) :
    minorPower (k + 1) X = 0 ↔ X.rank ≤ k := by
  rw [minorPower, Matrix.rank_le_iff_forall_det_submatrix_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ, forall_const, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _), sq_eq_zero_iff]

theorem minorPower_pos (X : Mat d) : 0 < minorPower (k + 1) X ↔ k < X.rank := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, minorPower_eq_zero, not_le, and_iff_right (minorPower_nonneg _ _)]

/-- This form of the minor test also checks that the coefficients give an injective pencil. -/
theorem minorPower_pencil {ι : Type} (B : (ι → ℝ) →ₗ[ℝ] Mat d) :
    (∀ x, x ≠ 0 → 0 < minorPower (k + 1) (B x)) ↔
      Function.Injective B ∧ ∀ X ∈ B.range, X ≠ 0 → k < X.rank := by
  constructor
  · intro h
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      by_contra hn
      have h' := (minorPower_pos _).mp (h x hn)
      simp [hx] at h'
    · rintro X ⟨x, rfl⟩ hn
      exact (minorPower_pos _).mp (h x (by rintro rfl; exact hn (map_zero B)))
  · rintro ⟨hi, hr⟩ x hx
    exact (minorPower_pos _).mpr (hr _ ⟨x, rfl⟩ (by rwa [← map_zero B, ne_eq, hi.eq_iff]))

/-- The objective vanishes exactly on normalized forbidden directions. -/
theorem residual_eq_zero (A : Fin m → Mat d) (x : Entry d → ℝ) :
    ((∑ i, (x i) ^ 2) - 1) ^ 2 + (∑ i, (measure A (matrixOf x) i) ^ 2) +
        minorPower (2 * r + 1) (matrixOf x) = 0 ↔
    ((∑ i, (x i) ^ 2) = 1 ∧ measure A (matrixOf x) = 0) ∧ (matrixOf x).rank ≤ 2 * r := by
  have h : 0 ≤ ∑ i, (measure A (matrixOf x) i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) h) (minorPower_nonneg _ _),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) h, sq_eq_zero_iff, sub_eq_zero,
    sumSquares_eq_zero, minorPower_eq_zero]

/-- A bounded universal polynomial inequality characterizes uniform recovery. -/
theorem uniform_box (a : Probe d m → ℝ) : Uniform r (unflatten a) ↔
    ∀ x : Entry d → ℝ, Box x →
      ((∑ i, (x i) ^ 2) - 1) ^ 2 + (∑ i, (measure (unflatten a) (matrixOf x) i) ^ 2) +
      (∑ I : Fin (2 * r + 1) ↪ Fin d, ∑ J : Fin (2 * r + 1) ↪ Fin d,
        ((matrixOf x).submatrix I J).det ^ 2) > 0 := by
  rw [uniform_iff]
  constructor
  · intro h x _
    refine lt_of_le_of_ne (add_nonneg
      (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (minorPower_nonneg _ _)) fun he => ?_
    obtain ⟨⟨hs, hm⟩, hr⟩ := (residual_eq_zero (r := r) (unflatten a) x).mp he.symm
    have h0 := h _ hr hm
    have hx : x = 0 := by
      funext ⟨i, j⟩
      exact congrArg (fun X : Mat d => X i j) h0
    simp [hx] at hs
  · intro h X hX h0
    by_contra hn
    let x : Entry d → ℝ := fun p => X p.1 p.2
    have hx : x ≠ 0 := by
      intro he
      apply hn
      ext i j
      exact congrFun he (i, j)
    obtain ⟨t, ht, hb, hs⟩ := normalize_to_box x hx
    apply (h (t • x) hb).ne'
    apply (residual_eq_zero (r := r) (unflatten a) (t • x)).mpr
    change (_ ∧ measure (unflatten a) (t • X) = 0) ∧ (t • X).rank ≤ 2 * r
    rw [map_smul, h0, smul_zero,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ht)]
    exact ⟨⟨hs, rfl⟩, hX⟩

#print axioms achievable_box
#print axioms normalize_to_box
#print axioms minorPower_eq_zero
#print axioms minorPower_pos
#print axioms minorPower_pencil
#print axioms residual_eq_zero
#print axioms uniform_box

end RA17
