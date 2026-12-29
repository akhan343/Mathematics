module
public import FR11.Frame

/-! # The Maurer–Cartan equation and the closed trace three-form -/

@[expose] public section
noncomputable section
open Matrix
open scoped ContDiff Matrix.Norms.Operator

namespace FR11.Cart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : P → E} (i j : Fin 4)

theorem smooth_pd (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (pd i f) :=
  (hf.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const

theorem pd_comm (hf : ContDiff ℝ ∞ f) (p : P) :
    pd i (pd j f) p = pd j (pd i f) p := by
  have hd := (hf.fderiv_right (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).differentiable (by simp) p
  have ht (a b : Fin 4) :
      pd a (pd b f) p = fderiv ℝ (fderiv ℝ f) p (e a) (e b) := by
    unfold pd
    rw [fderiv_clm_apply hd (differentiableAt_const (e b))]
    simp
  rw [ht, ht]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem pd_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : P) :
    pd i (f-g) p = pd i f p - pd i g p := by
  unfold pd
  rw [fderiv_sub (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

theorem pd_mul {a b : P → Mat} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (p : P) :
    pd i (fun x => a x * b x) p = a p * pd i b p + pd i a p * b p := by
  change pd i (a * b) p = _
  unfold pd
  rw [fderiv_mul' (ha.differentiable (by simp) p) (hb.differentiable (by simp) p)]
  rfl

theorem pd_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hf : ContDiff ℝ ∞ f) (p : P) :
    pd i (fun x => L (f x)) p = L (pd i f p) := by
  unfold pd
  exact congrArg (fun (c : P →L[ℝ] F) => c (e i))
    (L.comp_hasFDerivAt (hf.differentiable (by simp) p).hasFDerivAt).fderiv

theorem pd_period (hf : ContDiff ℝ ∞ f) (h : ∀ p, f (p + e j) = f p) (p : P) :
    pd i f (p + e j) = pd i f p := by
  have h1 := ((hf.differentiable (by simp) (p + e j)).hasFDerivAt).comp p
    ((hasFDerivAt_id (𝕜 := ℝ) p).add_const (e j))
  have eq : (f ∘ fun x => id x + e j) = f := funext h
  rw [eq] at h1
  exact (congrArg (fun (c : P →L[ℝ] E) => c (e i)) h1.fderiv).symm

def trL : Mat →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap Ix ℝ ℝ)

theorem smooth_tr {u : P → Mat} (h : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun p => trace (u p)) := trL.contDiff.comp h

theorem pd_trace {u : P → Mat} (h : ContDiff ℝ ∞ u) (p : P) :
    pd i (fun q => trace (u q)) p = trace (pd i u p) := pd_clm i trL h p

namespace Frame
variable (g : Frame)

theorem op_smooth : ContDiff ℝ ∞ g.U := by
  have H := @ContinuousLinearMap.contDiff ℝ Mat Mat _ Matrix.normedAddCommGroup
    Matrix.normedSpace _ _ ∞ (ContinuousLinearMap.id ℝ Mat)
  exact @ContDiff.comp ℝ P Mat Mat _ _ _ Matrix.normedAddCommGroup Matrix.normedSpace
    _ _ ∞ _ _ H g.smooth

theorem inv_smooth : ContDiff ℝ ∞ (fun p => (g.U p)⁻¹) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have h : ContDiffAt ℝ ∞ Ring.inverse (g.U p) := contDiffAt_ringInverse ℝ (g.unit p).unit
  simpa only [Matrix.nonsing_inv_eq_ringInverse, Function.comp_def] using h.comp p
    g.op_smooth.contDiffAt

def A (i : Fin 4) (p : P) : Mat := (g.U p)⁻¹ * pd i g.U p

theorem smA : ContDiff ℝ ∞ (g.A i) :=
  g.inv_smooth.mul (smooth_pd i g.op_smooth)

theorem perA (h : j = 2 ∨ j = 3) (p : P) : g.A i (p + e j) = g.A i p := by
  unfold A
  rw [g.periodic j h, pd_period i j g.op_smooth (g.periodic j h)]

theorem mul_A (p : P) : g.U p * g.A i p = pd i g.U p :=
  mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp (g.unit p))

theorem mc (p : P) :
    pd i (g.A j) p - pd j (g.A i) p = g.A j p * g.A i p - g.A i p * g.A j p := by
  have h (a b : Fin 4) : pd a (pd b g.U) p = g.U p *
      (pd a (g.A b) p + g.A a p * g.A b p) := by
    have he : pd b g.U = fun q => g.U q * g.A b q := (funext (g.mul_A b)).symm
    rw [he, pd_mul a g.op_smooth (g.smA b), ← g.mul_A a, mul_add, mul_assoc]
  have h' := pd_comm i j g.op_smooth p
  rw [h, h, (g.unit p).mul_right_inj] at h'
  rw [sub_eq_sub_iff_add_eq_add, h', add_comm]

end Frame
end FR11.Cart

