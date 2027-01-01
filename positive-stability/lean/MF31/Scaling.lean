module

public import MF31.Four
public import MF31.Examples
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FunProp

/-! # Two limitations of stronger conjectures
Instability is witnessed by an actual root, obtained by translation
to the imaginary axis and the intermediate value theorem. -/
@[expose] public section
noncomputable section
namespace MF31

def DStable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :=
  ∀ d : Fin n → ℝ, (∀ i, 0 < d i) → Stable (Matrix.diagonal d * A)

namespace Examples
open Matrix Spectral

def weights : Fin 4 → ℝ := ![1,4,3,4000]

private def poly (z : ℂ) : ℂ :=
  z^4 + 112216*z^3 + 3589389*z^2 + 117392796*z + 3754512000

private def a (x : ℝ) := 4*x+112216
private def b (x : ℝ) := 6*x^2+336648*x+3589389
private def c (x : ℝ) := 4*x^3+336648*x^2+7178778*x+117392796
private def d (x : ℝ) := x^4 + 112216*x^3 + 3589389*x^2 + 117392796*x + 3754512000

private theorem shifted (x : ℝ) (z : ℂ) : poly (x+z) =
    z^4 + a x*z^3 + b x*z^2 + c x*z + d x := by
  unfold poly a b c d
  push_cast
  ring

private theorem root : ∃ z : ℂ, 0 < z.re ∧ poly z = 0 := by
  let f := fun x => a x * b x * c x - c x ^ 2 - a x ^ 2 * d x
  have lo : f 0 < 0 := by norm_num [f,a,b,c,d]
  have hi : 0 < f 1 := by norm_num [f,a,b,c,d]
  have hf : Continuous f := by unfold f a b c d; fun_prop
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨lo.le,hi.le⟩)
  have hxp : 0 < x := hx.1.lt_of_ne (by intro he; subst x; exact lo.ne h)
  have ha : 0 < a x := by unfold a; positivity
  have hc : 0 < c x := by unfold c; positivity
  let y := Real.sqrt (c x/a x)
  have he : a x * y^2 = c x := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ c x/a x), mul_div_cancel₀ _ ha.ne']
  have hu : (y^2)^2 - b x*y^2 + d x = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha.ne')
    unfold f at h
    rw [← he] at h
    linarith only [h]
  refine ⟨x + Complex.I*y, by simpa, ?_⟩
  rw [shifted]
  have hey : (a x:ℂ) * (y:ℂ)^2 = c x := by exact_mod_cast he
  have huy : ((y:ℂ)^2)^2 - b x*(y:ℂ)^2 + d x = 0 := by exact_mod_cast hu
  rw [mul_pow, mul_pow, mul_pow, show Complex.I ^ 4 = 1 by norm_num,
    show Complex.I ^ 3 = -Complex.I by norm_num, Complex.I_sq, ← hey]
  linear_combination huy

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

private theorem eval (z : ℂ) :
    (shift (diagonal weights * four) z).det = poly z := by
  rw [det4]
  norm_num [Matrix.det_fin_three, Matrix.submatrix_apply,
    shift, Matrix.diagonal_mul, Matrix.one_apply, weights, four,
    RingHom.mapMatrix_apply, poly]
  ring

theorem scaled_negative :
    ∃ z ∈ spectrum ℂ ((diagonal weights * four).map (algebraMap ℝ ℂ)), z.re < 0 := by
  obtain ⟨z,hz,he⟩ := root
  refine ⟨-z, ?_, by simpa⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
  let A := diagonal weights * four
  change (scalar (Fin 4) (-z) - Complex.ofRealHom.mapMatrix A).det = 0
  rw [scalar_apply, ← smul_one_eq_diagonal, neg_smul, ← neg_add', Matrix.det_neg]
  change _ * (shift (diagonal weights * four) z).det = 0
  rw [eval, he, mul_zero]

theorem failure_D : IsP2 four ∧ Stable four ∧ ¬ DStable four := by
  refine ⟨four_both, stability_four four four_both, ?_⟩
  intro h
  obtain ⟨z,hz,hneg⟩ := scaled_negative
  exact hneg.not_ge (h weights (by intro i; fin_cases i <;> norm_num [weights]) z hz).le

end Examples
end MF31
