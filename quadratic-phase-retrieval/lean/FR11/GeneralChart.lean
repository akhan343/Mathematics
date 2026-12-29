module

public import FR11.GeneralColumns

/-!
# A periodic parametrization of the shell and its boundary orbits

The first two angles have scale π/2. The last two have scale 2π.
The radial coordinate is nonnegative everywhere on the parametrized shell.
-/

@[expose] public section

noncomputable section

open Matrix Complex
open scoped ContDiff Matrix.Norms.Elementwise

namespace FR11.Cart

def circle (t : ℝ) : ℂ := Complex.exp (t * angular)

def cs (s : ℝ) : ℝ := Real.cos (Real.pi / 2 * s)

def sn (s : ℝ) : ℝ := Real.sin (Real.pi / 2 * s)

@[simp] theorem cs_zero : cs 0 = 1 := by simp [cs]
@[simp] theorem cs_one : cs 1 = 0 := by simp [cs]
@[simp] theorem sn_zero : sn 0 = 0 := by simp [sn]
@[simp] theorem sn_one : sn 1 = 1 := by simp [sn]

theorem sn_cs (s : ℝ) : sn s ^ 2 + cs s ^ 2 = 1 :=
  Real.sin_sq_add_cos_sq _

@[simp] theorem circle_zero : circle 0 = 1 := by simp [circle]

@[simp] theorem circle_one : circle 1 = 1 := by
  simp [circle, angular]

theorem circle_add (s t : ℝ) : circle (s + t) = circle s * circle t := by
  rw [circle, ofReal_add, add_mul, Complex.exp_add]
  rfl

@[simp] theorem circle_shift (s : ℝ) : circle (s + 1) = circle s := by
  rw [circle_add, circle_one, mul_one]

@[simp] theorem norm_circle (s : ℝ) : ‖circle s‖ = 1 := by
  rw [circle, angular, ← mul_assoc, ← ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem circle_deriv : HasDerivAt circle angular 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).ofReal_comp).mul_const angular).cexp
  simpa [circle] using! h

theorem circle_smooth : ContDiff ℝ ∞ circle :=
  (Complex.ofRealCLM.contDiff.mul (contDiff_const (c := angular))).cexp

def chart (p : P) : Z :=
  ![((cs (p 0)^2 * cs (p 1) : ℝ) : ℂ) * circle (p 2),
    ((cs (p 0)^2 * sn (p 1) : ℝ) : ℂ) * circle (p 2 + p 3),
    ((sn (p 0)^2 : ℝ) : ℂ)]

theorem chart_smooth : ContDiff ℝ ∞ chart := by
  have hp (i : Fin 4) : ContDiff ℝ ∞ (fun p : P => p i) :=
    contDiff_apply ℝ (fun _ => ℝ) i
  have hc (i : Fin 4) : ContDiff ℝ ∞ (fun p : P => cs (p i)) :=
    (contDiff_const.mul (hp i)).cos
  have hs (i : Fin 4) : ContDiff ℝ ∞ (fun p : P => sn (p i)) :=
    (contDiff_const.mul (hp i)).sin
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (Complex.ofRealCLM.contDiff.comp (((hc 0).pow 2).mul (hc 1))).mul
      (circle_smooth.comp (hp 2))
  · exact (Complex.ofRealCLM.contDiff.comp (((hc 0).pow 2).mul (hs 1))).mul
      (circle_smooth.comp ((hp 2).add (hp 3)))
  · exact Complex.ofRealCLM.contDiff.comp ((hs 0).pow 2)

theorem chart_energy (p : P) :
    ∑ i, ‖chart p i‖ ^ 2 = (cs (p 0)^2)^2 + (sn (p 0)^2)^2 := by
  simp [chart, Fin.sum_univ_three, Complex.norm_real, Real.norm_eq_abs]
  simp only [mul_pow, sq_abs]
  linear_combination cs (p 0)^4 * sn_cs (p 1)

theorem chart_mem (p : P) : chart p ∈ shell := by
  have hs := sn_cs (p 0)
  change ((sn (p 0)^2 : ℝ) : ℂ).im = 0 ∧
    0 ≤ ((sn (p 0)^2 : ℝ) : ℂ).re ∧ _ ∧ _
  rw [ofReal_im, ofReal_re, chart_energy]
  refine ⟨rfl, sq_nonneg _, ?_, ?_⟩
  · nlinarith [sq_nonneg (sn (p 0)^2 - cs (p 0)^2),
      congrArg (fun x : ℝ => x^2) hs]
  · nlinarith [sq_nonneg (sn (p 0)*cs (p 0)), congrArg (fun x : ℝ => x^2) hs]

theorem chart_ne (p : P) : chart p ≠ 0 := by
  intro h
  have hp := (chart_mem p).2.2.1
  norm_num [h] at hp

theorem chart_periodic (i : Fin 4) (hi : i = 2 ∨ i = 3) (p : P) :
    chart (p + e i) = chart p := by
  rcases hi with rfl | rfl
  · simp [chart, e, add_right_comm (p 2) 1 (p 3)]
  · simp [chart, e, ← add_assoc]

theorem chart_top (p : P) (h : p 0 = 1) (r : ℝ) :
    chart (p + r • e 2) = chart p := by
  simp [chart, h, e]

theorem chart_left (p : P) (h : p 1 = 0) (r : ℝ) :
    chart (p + r • e 3) = chart p := by
  simp [chart, h, e]

theorem chart_right (p : P) (h : p 1 = 1) (r : ℝ) :
    chart (p + r • e 3) = chart (p + r • e 2) := by
  simp [chart, h, e, add_comm r (p 3), add_assoc]

theorem chart_vertical (p : P) (h : p 0 = 0) (r : ℝ) :
    chart (p + r • e 2) = circle r • chart p := by
  funext i
  fin_cases i <;> simp [chart, h, e, circle_add] <;> ring

end FR11.Cart
