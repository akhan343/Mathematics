module

public import MF31.Defs
public import TauCeti.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Sharpness in dimension three

For the cyclic permutation matrix T, use tI+T for P and
(t+2)I+2T−T² for P². The off-axis modes approach the boundaries of
the two sectors as t tends to zero through positive values.
-/

@[expose] public section
noncomputable section

namespace MF31.Sharp
open Matrix

abbrev Triple := Matrix (Fin 3) (Fin 3) ℝ

def circ (a b c : ℝ) : Triple := !![a,b,c; c,a,b; b,c,a]
def first (t : ℝ) : Triple := circ t 1 0
def second (t : ℝ) : Triple := circ (t+2) 2 (-1)

private theorem minor_pos {k : ℕ} {A : Triple} {S : Finset (Fin 3)}
    (f : Fin k → Fin 3) (h : Function.Injective f)
    (e : Finset.univ.map (⟨f,h⟩ : Fin k ↪ Fin 3) = S)
    (v : 0 < (A.submatrix f f).det) : 0 < A.principalMinor S := by
  let g : (Finset.univ : Finset (Fin k)) ≃ Fin k :=
    ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← e, ← Matrix.principalMinor_submatrix, Matrix.principalMinor_def]
  rw [← Matrix.det_submatrix_equiv_self g (A.submatrix f f)] at v
  exact v

private theorem circP {a b c : ℝ} (ha : 0 < a) (hb : b*c ≤ 0) (h : 0 < (circ a b c).det) :
    IsP (circ a b c) := by
  have hpair : 0 < a * a - b * c := sub_pos.mpr (lt_of_le_of_lt hb (by positivity))
  have cover : ∀ S : Finset (Fin 3), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨
      S = {0,1} ∨ S = {0,2} ∨ S = {1,2} ∨ S = Finset.univ := by decide
  intro S hs
  rcases cover S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp at hs
  · apply minor_pos ![0] (by decide) (by decide)
    simp only [Matrix.det_fin_one, Matrix.submatrix_apply]
    simpa [circ] using ha
  · apply minor_pos ![1] (by decide) (by decide)
    simp only [Matrix.det_fin_one, Matrix.submatrix_apply]
    simpa [circ] using ha
  · apply minor_pos ![2] (by decide) (by decide)
    simp only [Matrix.det_fin_one, Matrix.submatrix_apply]
    simpa [circ] using ha
  · apply minor_pos ![0,1] (by decide) (by decide)
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply]
    simpa [circ] using hpair
  · apply minor_pos ![0,2] (by decide) (by decide)
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply]
    simpa [circ, mul_comm] using hpair
  · apply minor_pos ![1,2] (by decide) (by decide)
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply]
    simpa [circ] using hpair
  · apply minor_pos (id : Fin 3 → Fin 3) Function.injective_id (by decide)
    exact h

theorem first_P (t : ℝ) (ht : 0 < t) : IsP (first t) := by
  apply circP ht (by simp)
  simp [circ, Matrix.det_fin_three]
  positivity

theorem second_square (t : ℝ) :
    second t * second t = circ (t^2 + 4*t) (9+4*t) (-2*t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [second, circ, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem second_P2 (t : ℝ) (ht : 0 < t) : IsP2 (second t) := by
  have hp : 0 < (second t).det := by
    have he : (second t).det = (t+2)^3 + 7 + 6*(t+2) := by
      simp [second, circ, Matrix.det_fin_three]
      ring
    rw [he]
    positivity
  refine ⟨circP (by positivity) (by norm_num) hp, ?_⟩
  rw [second_square]
  apply circP (by positivity) (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht.le))
  rw [← second_square, Matrix.det_mul]
  exact mul_pos hp hp

theorem circ_rank (a b c : ℝ) : (circ a b c - (a+b+c) • 1).rank ≤ 2 := by
  let U : Matrix (Fin 3) (Fin 2) ℝ := !![1,0; 0,1; -1,-1]
  let V : Matrix (Fin 2) (Fin 3) ℝ := !![-b-c,b,c; c,-b-c,b]
  have he : circ a b c - (a+b+c) • 1 = U * V := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, V, circ, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using U.rank_le_card_width)

def mode (a b c : ℝ) : ℂ := ⟨a - (b+c)/2, (b-c)*Real.sqrt 3/2⟩

theorem circ_mode (a b c : ℝ) :
    mode a b c ∈ spectrum ℂ ((circ a b c).map (algebraMap ℝ ℂ)) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly,
    Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  have poly (z : ℂ) :
      (z • 1 - (circ a b c).map (algebraMap ℝ ℂ)).det =
      (z-a-b-c) * ((z-a+((b:ℂ)+c)/2)^2 + 3*((b:ℂ)-c)^2/4) := by
    simp [circ, Matrix.det_fin_three, Complex.coe_algebraMap]
    ring
  have hi : mode a b c - a + ((b:ℂ)+c)/2 = Complex.I * (((b:ℂ)-c)*Real.sqrt 3/2) := by
    apply Complex.ext <;> simp [mode]
  have hr : ((Real.sqrt 3 : ℝ) : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [poly, hi, mul_pow, Complex.I_sq, div_pow, mul_pow, hr]
  ring

/-- No larger coefficient than three can hold uniformly in the single
power sector test on the closed left half-plane. -/
theorem sharp_P (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ IsP (first t) ∧ (first t - (t+1) • 1).rank ≤ 2 ∧
      ∃ z ∈ spectrum ℂ ((first t).map (algebraMap ℝ ℂ)),
        z.re < 0 ∧ 3*z.re^2 < z.im^2 ∧ z.im^2 < (3+ε)*z.re^2 := by
  let t := min (1/4 : ℝ) (ε/100)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have hq : t ≤ 1/4 := min_le_left _ _
  have hs : t ≤ ε/100 := min_le_right _ _
  refine ⟨t, ht, first_P t ht, ?_, _, circ_mode t 1 0, ?_⟩
  · simpa [first] using circ_rank t 1 0
  have hlow : 1/16 ≤ (t-1/2)^2 := by
    nlinarith [sq_nonneg (t-1/4)]
  have hy : (mode t 1 0).im^2 = 3/4 := by
    norm_num [mode, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [hy]
  simp only [mode, add_zero]
  exact ⟨by linarith, by nlinarith, by nlinarith [mul_le_mul_of_nonneg_left hlow hε.le]⟩

/-- No smaller coefficient than three can hold uniformly in the two-power
sector test. Both sharpness witnesses have order three. -/
theorem sharp_P2 (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ IsP2 (second t) ∧ (second t - (t+3) • 1).rank ≤ 2 ∧
      ∃ z ∈ spectrum ℂ ((second t).map (algebraMap ℝ ℂ)),
        0 < z.re ∧ (3-ε)*z.re^2 < z.im^2 ∧ z.im^2 < 3*z.re^2 := by
  let t := min (1/4 : ℝ) (ε/100)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have hq : t ≤ 1/4 := min_le_left _ _
  have hs : t ≤ ε/100 := min_le_right _ _
  refine ⟨t, ht, second_P2 t ht, ?_, _, circ_mode (t+2) 2 (-1), ?_⟩
  · rw [show t+3 = t+2+2+(-1) by ring]
    exact circ_rank _ _ _
  have hlow : 1 ≤ (t+3/2)^2 := by nlinarith
  have hy : (mode (t+2) 2 (-1)).im^2 = 27/4 := by
    simp only [mode, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have hx : (mode (t+2) 2 (-1)).re = t+3/2 := by simp only [mode]; ring
  rw [hy, hx]
  exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left hlow hε.le], by nlinarith⟩

end MF31.Sharp
