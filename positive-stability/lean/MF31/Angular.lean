module

public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

/-!
# Integrating the logarithm of a linear factor on rays

We derive the angular integral used in the Obrechkoff bound, including
rays through a root. Such singularities occur at a single log-radius.
-/

@[expose] public section
namespace MF31.Angular
open MeasureTheory Real
noncomputable section

def kernel (t x : ℝ) : ℝ :=
  -log ‖1 - Complex.exp ((-↑|x| : ℂ) + t * Complex.I)‖

def energy (t : ℝ) := π^2/3 - π*|t| + t^2/2

private def term (t : ℝ) (n : ℕ) (x : ℝ) :=
  exp (-(n:ℝ) * |x|) * cos (n*t) / n

private theorem summation (t x : ℝ) (hx : x ≠ 0) :
    HasSum (fun n => term t n x) (kernel t x) := by
  have h : ‖Complex.exp ((-↑|x| : ℂ) + t * Complex.I)‖ < 1 := by
    simp [Complex.norm_exp, abs_pos.mpr hx]
  have hs := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log h)
  rw [Complex.neg_re, Complex.log_re] at hs
  apply hs.congr_fun
  intro n
  simp [term, ← Complex.exp_natCast_mul, Complex.exp_re]

private theorem decay (n : ℕ) (hn : 0 < n) :
    (∫ x : ℝ, exp (-(n:ℝ)*|x|)) = 2 / n := by
  rw [integral_comp_abs (f := fun x => exp (-(n:ℝ)*x)),
    integral_exp_mul_Ioi (by exact neg_neg_of_pos (by positivity)) 0]
  simp [div_eq_mul_inv]

private theorem term_int (t : ℝ) (n : ℕ) : Integrable (term t n) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · unfold term
    simp
  have h : Integrable fun x : ℝ => exp (-(n:ℝ)*|x|) := by
    by_contra hi
    have he := decay n hn
    rw [integral_undef hi] at he
    exact (by positivity : (0:ℝ) < 2/n).ne he
  exact (h.mul_const _).div_const _

private theorem term_eval (t : ℝ) (n : ℕ) :
    (∫ x, term t n x) = 2 * (1/(n:ℝ)^2 * cos (n*t)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [term]
  unfold term
  rw [integral_div,integral_mul_const,decay n hn]
  ring

private theorem term_bound (t : ℝ) (n : ℕ) (x : ℝ) :
    ‖term t n x‖ ≤ term 0 n x := by
  simp only [term, norm_div, norm_mul, Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_of_nonneg (Nat.cast_nonneg n), Real.norm_eq_abs, mul_zero, cos_zero, mul_one]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)) (by positivity)

private theorem term_summable (t : ℝ) :
    Summable (fun n => ∫ x, ‖term t n x‖) := by
  apply Summable.of_nonneg_of_le (f := fun n : ℕ => 2 * (1 / (n:ℝ)^2))
  · intro n
    exact integral_nonneg (fun _ => norm_nonneg _)
  · intro n
    have h := integral_mono (term_int t n).norm (term_int 0 n) (term_bound t n)
    simpa [term_eval] using h
  exact ((Real.summable_one_div_nat_pow (p:=2)).mpr (by decide)).mul_left 2

private theorem bernoulli_eval (x : ℝ) :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x =
    x^2-x+1/6 := by
  norm_num [Polynomial.bernoulli, Finset.sum_range_succ, Nat.choose, bernoulli_two,
    bernoulli_one, bernoulli_zero, Polynomial.eval_monomial]
  ring

private theorem cosine_series (t : ℝ) (ht : |t| ≤ 2*π) :
    HasSum (fun n : ℕ => 2 * (1/(n:ℝ)^2 * cos (n*t))) (energy t) := by
  have h : |t|/(2*π) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by simpa)⟩
  have hs := (hasSum_one_div_nat_pow_mul_cos (k:=1) one_ne_zero h).mul_left 2
  rw [Nat.mul_one, bernoulli_eval] at hs
  norm_num [Nat.factorial] at hs
  convert hs using 1
  · funext n
    rw [show 2*π*(n:ℝ)*(|t|/(2*π)) = |(n:ℝ)*t| by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ ↑n)]
      field_simp, cos_abs, one_div]
  · unfold energy
    field_simp
    rw [← sq_abs t]
    ring

theorem ae_ne (c : ℝ) : ∀ᵐ x : ℝ, x ≠ c :=
  ae_iff.mpr (by simp)

theorem kernel_eval (t : ℝ) (ht : |t| ≤ 2*π) :
    (∫ x, kernel t x) = energy t := by
  have hs := hasSum_integral_of_summable_integral_norm (term_int t) (term_summable t)
  simp_rw [term_eval] at hs
  rw [← hs.unique (cosine_series t ht)]
  apply integral_congr_ae
  filter_upwards [ae_ne 0] with x hx
  exact (summation t x hx).tsum_eq.symm

theorem kernel_int (t : ℝ) : Integrable (kernel t) := by
  have h : Integrable (kernel 0) := by
    by_contra hi
    have h₀ := kernel_eval 0 (by simp [pi_pos.le])
    rw [integral_undef hi] at h₀
    simp [energy] at h₀
    exact (by positivity : (0:ℝ) < π^2/3).ne h₀
  apply h.mono
  · unfold kernel
    apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards [ae_ne 0] with x hx
  have hs := (summation t x hx)
  have hz := (summation 0 x hx)
  rw [← hs.tsum_eq, ← hz.tsum_eq]
  exact (norm_tsum_le_tsum_norm hs.summable.norm).trans
    ((hs.summable.norm.tsum_le_tsum (fun n => term_bound t n x) hz.summable).trans
    (Real.le_norm_self _))

end
end MF31.Angular
