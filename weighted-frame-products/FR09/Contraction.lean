module
public import FR09.Circulant
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Right-inverse certificates for the complementary correlation equations

A secant estimate directly from the Cayley formula replaces differentiation.
The final theorem has finite-dimensional hypotheses on anchors and a right inverse.
-/
@[expose] public section
noncomputable section
open Metric
open scoped NNReal ComplexConjugate

namespace FR09.Cert

section Banach

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- The residual coordinates form the domain of the fixed point map. -/
theorem zero_of_secant (f : E → E) (r : ℝ) (hr : 0 ≤ r)
    (hf : ‖f 0‖ ≤ r / 2)
    (hs : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖f x - f y - (x-y)‖ ≤ (1/2 : ℝ) * ‖x-y‖) :
    ∃ x, ‖x‖ ≤ r ∧ f x = 0 := by
  let T (x : E) := x - f x
  have hT (x y : E) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
      ‖T x - T y‖ ≤ (1/2 : ℝ) * ‖x-y‖ := by
    rw [show T x - T y = -(f x - f y - (x-y)) by unfold T; abel, norm_neg]
    exact hs x y hx hy
  have hm : Set.MapsTo T (closedBall 0 r) (closedBall 0 r) := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    have he := hT x 0 hx (by simpa)
    rw [sub_zero] at he
    have h₀ : ‖T 0‖ ≤ r / 2 := by simpa [T] using hf
    linarith [norm_sub_norm_le (T x) (T 0)]
  have hl : LipschitzOnWith (1/2 : ℝ≥0) T (closedBall 0 r) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [mem_closedBall_zero_iff] at hx hy
    simpa [dist_eq_norm] using hT x y hx hy
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hm
    (show ContractingWith (1/2 : ℝ≥0) _ from ⟨by norm_num, hl.mapsToRestrict hm⟩)
    (show (0 : E) ∈ closedBall 0 r by simpa) (edist_ne_top _ _)
  refine ⟨x,mem_closedBall_zero_iff.mp hx,?_⟩
  change x - f x = x at hfix
  exact sub_eq_self.mp hfix

/-- Uniform bounds after applying a right inverse. No square-system assumption. -/
theorem zero_of_scaled_secant (f : E → E) {s : ℝ} (hs : 0 < s)
    (hf : ‖f 0‖ ≤ s / 1024)
    (he : ∀ x y, ‖f x - f y - (x-y)‖ ≤ (64 / s) * (‖x‖ + ‖y‖) * ‖x-y‖) :
    ∃ x, ‖x‖ ≤ s / 256 ∧ f x = 0 := by
  refine zero_of_secant _ _ (by positivity) (by linarith) ?_
  intro x y hx hy
  apply (he x y).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [div_mul_eq_mul_div, div_le_iff₀ hs]
  linarith

/-- Euclidean specialization using a residual bound, a right inverse of the
linear term, and a secant estimate for the full system. -/
theorem zero_of_right_inverse {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedSpace ℝ E] (f : U → E) (J : U →ₗ[ℝ] E) (P : E →ₗ[ℝ] U)
    {s : ℝ} (hs : 0 < s) (hf : ‖f 0‖ ≤ s / 1024)
    (hi : ∀ x, J (P x) = x) (hp : ∀ x, ‖P x‖ ≤ (2/s) * ‖x‖)
    (he : ∀ x y, ‖f x - f y - J (x-y)‖ ≤ 16*s * (‖x‖ + ‖y‖) * ‖x-y‖) :
    ∃ x, ‖x‖ ≤ s / 256 ∧ f (P x) = 0 := by
  refine zero_of_scaled_secant (fun x => f (P x)) hs (by simpa) ?_
  intro x y
  have h := he (P x) (P y)
  rw [← map_sub, hi] at h
  apply h.trans
  calc
    _ ≤ 16*s * ((2/s)*‖x‖ + (2/s)*‖y‖) * ((2/s)*‖x-y‖) := by
      gcongr <;> apply hp
    _ = _ := by field_simp; ring

end Banach

/-- The real Cayley parameter for a complex phase. -/
def q (t : ℝ) : ℂ := (1 + Complex.I * t) / (1 - Complex.I * t)

private theorem den_norm (t : ℝ) : 1 ≤ ‖1 - Complex.I * (t : ℂ)‖ := by
  simpa using Complex.abs_re_le_norm (1 - Complex.I * (t : ℂ))

private theorem den_ne (t : ℝ) : 1 - Complex.I * (t : ℂ) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (den_norm t))

@[simp] theorem q_zero : q 0 = 1 := by simp [q]

@[simp] theorem q_neg (t : ℝ) : q (-t) = star (q t) := by
  simp [q, sub_eq_add_neg]

@[simp] theorem norm_q (t : ℝ) : ‖q t‖ = 1 := by
  have he : 1 + Complex.I * (t : ℂ) = conj (1 - Complex.I * (t : ℂ)) := by simp [sub_eq_add_neg]
  rw [q, Complex.norm_div, he, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (den_ne t))]

private def recip (t : ℝ) : ℂ := (1 - Complex.I * t)⁻¹

private theorem norm_recip (t : ℝ) : ‖recip t‖ ≤ 1 := by
  rw [recip, norm_inv, ← one_div]
  simpa using one_div_le_one_div_of_le zero_lt_one (den_norm t)

private theorem recip_sub (t : ℝ) : ‖recip t - 1‖ ≤ |t| := by
  have he : recip t - 1 = Complex.I * t * recip t := by
    unfold recip
    field_simp [den_ne t]
    ring
  rw [he, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_recip t)

private theorem q_diff (x y : ℝ) :
    q x - q y = (2 * Complex.I * (↑(x-y) : ℂ)) * (recip x * recip y) := by
  unfold q recip
  rw [Complex.ofReal_sub]
  field_simp [den_ne x, den_ne y]
  ring

private theorem q_sub (t : ℝ) : ‖q t - 1‖ ≤ 2 * |t| := by
  have h := q_diff t 0
  rw [q_zero, sub_zero, show recip 0 = 1 by simp [recip], mul_one] at h
  rw [h, norm_mul, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) (norm_recip t)

/-- Nonlinear remainder in one variable, in secant form. -/
theorem q_secant (x y : ℝ) :
    ‖q x - q y - 2 * Complex.I * (↑(x-y) : ℂ)‖ ≤ 2 * |x-y| * (|x|+|y|) := by
  rw [q_diff, ← mul_sub_one, norm_mul, norm_mul, norm_mul, Complex.norm_two,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show recip x * recip y - 1 = (recip x - 1) * recip y + (recip y - 1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (le_trans (mul_le_of_le_one_right (norm_nonneg _) (norm_recip y))
    (recip_sub x)) (recip_sub y)


private theorem q_mul_secant (x u y : ℝ) :
    ‖(q x - q u) * q y - 2 * Complex.I * (↑(x-u) : ℂ)‖ ≤
      2 * (|x-u| * |x|) + 2 * (|x-u| * |u|) + 4 * (|x-u| * |y|) := by
  let a := 2 * Complex.I * (↑(x-u) : ℂ)
  rw [show (q x - q u) * q y - a = (q x - q u - a) * q y + a * (q y - 1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_q, mul_one, norm_mul]
  have ha : ‖a‖ = 2 * |x-u| := by
    rw [show a = 2 * Complex.I * (↑(x-u) : ℂ) from rfl, norm_mul, norm_mul,
      Complex.norm_two, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [ha]
  apply (add_le_add (q_secant x u)
    (mul_le_mul_of_nonneg_left (q_sub y) (show 0 ≤ 2*|x-u| by positivity))).trans
  exact le_of_eq (by ring)

private theorem product_secant (x u y v : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z * (q x * q (-y)) - z * (q u * q (-v)) -
        z * (2 * Complex.I * (↑((x-u)-(y-v)) : ℂ))‖ ≤
      (2 * (|x-u| * |x|) + 2 * (|x-u| * |u|) + 4 * (|x-u| * |y|)) +
      (2 * (|y-v| * |y|) + 2 * (|y-v| * |v|) + 4 * (|y-v| * |u|)) := by
  rw [← mul_sub, ← mul_sub, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hz).trans
  have he : q x * q (-y) - q u * q (-v) - 2 * Complex.I * (↑((x-u)-(y-v)) : ℂ) =
      ((q x - q u) * q (-y) - 2 * Complex.I * (↑(x-u) : ℂ)) +
      ((q (-y) - q (-v)) * q u - 2 * Complex.I * (↑((-y)-(-v)) : ℂ)) := by
    push_cast
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  exact add_le_add (by simpa only [abs_neg] using q_mul_secant x u (-y))
    (by simpa only [← neg_sub', abs_neg, abs_sub_comm v y] using q_mul_secant (-y) (-v) u)

abbrev Vec (ι : Type*) := EuclideanSpace ℝ ι

section Sums
variable {ι : Type*} [Fintype ι]

private theorem cauchy (D X : Vec ι) (e f : Equiv.Perm ι) :
    (∑ j, |D (e j)| * |X (f j)|) ≤ ‖D‖ * ‖X‖ := by
  have he : ∑ j, |D (e j)| ^ 2 = ‖D‖ ^ 2 := by
    rw [Equiv.sum_comp e (fun j => |D j| ^ 2), EuclideanSpace.norm_sq_eq]
    simp
  have hf : ∑ j, |X (f j)| ^ 2 = ‖X‖ ^ 2 := by
    rw [Equiv.sum_comp f (fun j => |X j| ^ 2), EuclideanSpace.norm_sq_eq]
    simp
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |D (e j)|)
    (fun j => |X (f j)|)
  rw [he, hf, ← mul_pow] at h
  exact le_of_sq_le_sq h (by positivity)

/-- The autocorrelation on a combined list of anchors. -/
def R (z : ι → ℂ) (e : Equiv.Perm ι) (X : Vec ι) : ℂ :=
  ∑ j, (z j * star (z (e j))) * (q (X j) * q (-X (e j)))

/-- Its linear term at zero. -/
def L (z : ι → ℂ) (e : Equiv.Perm ι) (X : Vec ι) : ℂ :=
  ∑ j, (z j * star (z (e j))) * (2 * Complex.I * (↑(X j - X (e j)) : ℂ))

/-- Dimension-free estimate for a single shift, with directions specified
independently for both sequences before tying conjugate coordinates. -/
theorem R_secant {z : ι → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1) (e : Equiv.Perm ι) (X Y : Vec ι) :
    ‖R z e X - R z e Y - L z e (X-Y)‖ ≤ 8 * (‖X‖ + ‖Y‖) * ‖X-Y‖ := by
  let D := X - Y
  unfold R L
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (g := fun j =>
    (2*(|D j| * |X j|)+2*(|D j| * |Y j|)+4*(|D j| * |X (e j)|)) +
    (2*(|D (e j)| * |X (e j)|)+2*(|D (e j)| * |Y (e j)|)+4*(|D (e j)| * |Y j|)))
    (fun j _ => ?_)).trans
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h₁ := cauchy D X (Equiv.refl ι) (Equiv.refl ι)
    have h₂ := cauchy D Y (Equiv.refl ι) (Equiv.refl ι)
    have h₃ := cauchy D X (Equiv.refl ι) e
    have h₄ := cauchy D X e e
    have h₅ := cauchy D Y e e
    have h₆ := cauchy D Y e (Equiv.refl ι)
    simp only [Equiv.refl_apply, D] at *
    linarith
  · simp only [D, PiLp.sub_apply]
    apply product_secant
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hz _)).trans (hz _)

theorem uniform_bound {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hc : (Fintype.card ι : ℝ) ≤ s ^ 2) (X : Vec ι) (hX : ∀ j, |X j| ≤ t) :
    ‖X‖ ≤ s * t := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _ : ι, t^2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hX j) _
    _ = (Fintype.card ι : ℝ) * t^2 := by simp
    _ ≤ (s*t)^2 := by rw [mul_pow]; gcongr
end Sums

section Equations

variable {G κ ι : Type*} [Fintype G] [AddCommGroup G] [Fintype κ] [Fintype ι]

/-- Ways of packing independent real equations for shifts. -/
structure Readout (G ι : Type*) [AddCommGroup G] where
  shift : ι → G
  projection : ι → ℂ →ₗ[ℝ] ℝ
  bounded : ∀ i z, |projection i z| ≤ ‖z‖
  separates : ∀ c : G → ℂ, (∀ s, c (-s) = star (c s)) →
    (∀ i, projection i (c (shift i)) = 0) → ∀ s, s ≠ 0 → c s = 0

/-- The map from free variables to the two lists of phase increments.
The squared norm allows a variable to occur twice. -/
structure Layout (G κ : Type*) [Fintype G] [AddCommGroup G] [Fintype κ] where
  expand : Vec κ →ₗ[ℝ] Vec (G ⊕ G)
  paired : ∀ x j, expand x (.inl (-j)) = -expand x (.inl j)
  energy : ∀ x, ‖expand x‖ ≤ Real.sqrt 2 * ‖x‖

def perm (s : G) : Equiv.Perm (G ⊕ G) :=
  Equiv.sumCongr (Equiv.addRight s) (Equiv.addRight s)

def residual (w : Readout G ι) (e : Layout G κ) (z : G ⊕ G → ℂ) (x : Vec κ) : Vec ι :=
  WithLp.toLp 2 fun i => w.projection i (R z (perm (w.shift i)) (e.expand x))

def linearPart (w : Readout G ι) (e : Layout G κ) (z : G ⊕ G → ℂ) (x : Vec κ) : Vec ι :=
  WithLp.toLp 2 fun i => w.projection i (L z (perm (w.shift i)) (e.expand x))

/-- Derivation of the bound 32√d for the real correlation equations, in
the form of a secant inequality whose quadratic coefficient is half this. -/
theorem system_secant (w : Readout G ι) (e : Layout G κ) {z : G ⊕ G → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ 1) (hc : Fintype.card ι ≤ Fintype.card G) (x y : Vec κ) :
    ‖residual w e z x - residual w e z y - linearPart w e z (x-y)‖ ≤
      16 * Real.sqrt (Fintype.card G) * (‖x‖ + ‖y‖) * ‖x-y‖ := by
  rw [show 16 * Real.sqrt (Fintype.card G) * (‖x‖ + ‖y‖) * ‖x-y‖ =
      Real.sqrt (Fintype.card G) * (16 * (‖x‖ + ‖y‖) * ‖x-y‖) by ring]
  apply uniform_bound (by positivity) (by positivity)
    (by rw [Real.sq_sqrt (by positivity)]; exact_mod_cast hc)
  intro i
  simp only [residual, linearPart, PiLp.sub_apply, ← map_sub]
  apply (w.bounded i _).trans
  have h := R_secant hz (perm (w.shift i)) (e.expand x) (e.expand y)
  rw [← map_sub] at h
  refine h.trans ?_
  calc
    _ ≤ 8 * (Real.sqrt 2 * ‖x‖ + Real.sqrt 2 * ‖y‖) * (Real.sqrt 2 * ‖x-y‖) := by
      gcongr <;> apply e.energy
    _ = _ := by
      rw [← mul_add, show ∀ a b c : ℝ, 8 * (a*b) * (a*c) = 8 * a^2 * b * c by intros; ring,
        Real.sq_sqrt (by norm_num)]
      ring

omit [Fintype G] in
theorem Admissible_bound {a b : G → ℂ} (h : Admissible a b) (j : G ⊕ G) :
    ‖Sum.elim a b j‖ ≤ 1 := by
  cases j with
  | inl j =>
    by_cases he : j = 0
    · simp [he, h.zero]
    · exact (h.unitA _ he).le
  | inr j => exact (h.unitB _).le

def phaseA (a : G → ℂ) (X : Vec (G ⊕ G)) : G → ℂ := fun j => a j * q (X (.inl j))
def phaseB (b : G → ℂ) (X : Vec (G ⊕ G)) : G → ℂ := fun j => b j * q (X (.inr j))

theorem phase_admissible {a b : G → ℂ} (h : Admissible a b) (e : Layout G κ) (x : Vec κ) :
    Admissible (phaseA a (e.expand x)) (phaseB b (e.expand x)) where
  zero := by simp [phaseA,h.zero]
  reflection j := by simp [phaseA,h.reflection,e.paired]
  unitA j hj := by simp [phaseA,h.unitA j hj]
  unitB j := by simp [phaseB,h.unitB]

theorem phase_corr (a b : G → ℂ) (X : Vec (G ⊕ G)) (s : G) :
    corr (phaseA a X) (phaseB b X) s = R (Sum.elim a b) (perm s) X := by
  simp only [corr, phaseA, phaseB, R, Finset.sum_add_distrib, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, perm, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.coe_addRight, q_neg, star_mul']
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem corr_reflection (a b : G → ℂ) (s : G) : corr a b (-s) = star (corr a b s) := by
  unfold corr
  rw [star_sum]
  apply Fintype.sum_equiv (Equiv.addRight (-s))
  intro j
  simp [mul_comm]

theorem corr_zero [DecidableEq G] {a b : G → ℂ} (h : Admissible a b) :
    corr a b 0 = (2 * Fintype.card G - 1 : ℂ) := by
  have hh (j : G) : a j * star (a j) = 1 - if j = 0 then 1 else 0 := by
    by_cases hj : j = 0
    · simp [hj,h.zero]
    · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h.unitA j hj]
      simp [hj]
  have hb (j : G) : b j * star (b j) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h.unitB]
    simp
  simp only [corr, add_zero, hh, hb, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp
  ring

omit [Fintype ι] in
theorem frame_of_residual_zero [DecidableEq G] {a b : G → ℂ} (h : Admissible a b)
    (w : Readout G ι) (e : Layout G κ) {x : Vec κ}
    (hx : residual w e (Sum.elim a b) x = 0) : ExistsETF (Fintype.card G) := by
  have hadm := phase_admissible h e x
  apply complementary_frame hadm
  intro s
  by_cases hs : s = 0
  · simpa [hs] using corr_zero hadm
  rw [ite_eq_right hs]
  refine w.separates _ (corr_reflection _ _) ?_ s hs
  intro i
  rw [phase_corr]
  exact congrArg (fun v : Vec ι => v i) hx

/-- A certificate stated directly with the explicit linear term. Only its action
on the right inverse is needed, so no derivative is assumed. -/
theorem frame_of_right_inverse [DecidableEq G] {a b : G → ℂ} (h : Admissible a b)
    (w : Readout G ι) (e : Layout G κ) (hc : Fintype.card ι ≤ Fintype.card G)
    (h0 : ∀ i, |w.projection i (corr a b (w.shift i))| ≤ 1 / 1024)
    (P : Vec ι →ₗ[ℝ] Vec κ)
    (hi : ∀ x, linearPart w e (Sum.elim a b) (P x) = x)
    (hp : ∀ x, ‖P x‖ ≤ (2 / Real.sqrt (Fintype.card G)) * ‖x‖) :
    ExistsETF (Fintype.card G) := by
  let z := Sum.elim a b
  let s : ℝ := Real.sqrt (Fintype.card G)
  have hs : 0 < s := by unfold s; positivity
  have hF : ‖residual w e z (P 0)‖ ≤ s / 1024 := by
    rw [show s / 1024 = s * (1/1024) by ring]
    apply uniform_bound hs.le (by norm_num) (by
      unfold s
      rw [Real.sq_sqrt (by positivity)]
      exact_mod_cast hc)
    intro i
    have he (t : G) : R z (perm t) 0 = corr a b t := by
      rw [← phase_corr]
      simp [phaseA, phaseB, corr]
    simpa only [residual, map_zero, PiLp.toLp_apply, he] using h0 i
  suffices ∃ x, ‖x‖ ≤ s / 256 ∧ residual w e z (P x) = 0 by
    obtain ⟨x,_,hx⟩ := this
    exact frame_of_residual_zero h w e hx
  refine zero_of_scaled_secant (fun x => residual w e z (P x)) hs hF ?_
  intro x y
  have h' := system_secant w e (Admissible_bound h) hc (P x) (P y)
  rw [← map_sub, hi] at h'
  apply h'.trans
  calc
    _ ≤ 16*s * ((2/s)*‖x‖ + (2/s)*‖y‖) * ((2/s)*‖x-y‖) := by
      gcongr <;> apply hp
    _ = _ := by field_simp; ring

end Equations


section Gram
open Matrix
open scoped RealInnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Quantitative surjectivity, including existence of a bounded linear right inverse. -/
theorem right_inverse (J : Vec κ →ₗ[ℝ] Vec ι) {s : ℝ} (hs : 0 < s)
    (h : ∀ y, s / 2 * ‖y‖ ≤ ‖J.adjoint y‖) :
    ∃ P : Vec ι →ₗ[ℝ] Vec κ, (∀ x, J (P x) = x) ∧ (∀ x, ‖P x‖ ≤ 2 / s * ‖x‖) ∧
      (∀ x y, J y = 0 → ⟪P x,y⟫ = 0) := by
  let B := J.comp J.adjoint
  have he (y : Vec ι) : ‖J.adjoint y‖ ^ 2 = ⟪B y,y⟫ := by
    rw [← real_inner_self_eq_norm_sq, LinearMap.adjoint_inner_right]
    rfl
  have hi : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have hy' : ‖J.adjoint y‖ = 0 := by
      have hh := he y
      rw [hy, inner_zero_left] at hh
      exact sq_eq_zero_iff.mp hh
    rw [← norm_eq_zero]
    by_contra hyn
    have := mul_pos (show 0 < s/2 by positivity) ((norm_nonneg _).lt_of_ne (Ne.symm hyn))
    linarith [h y]
  let b := LinearEquiv.ofBijective B ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨J.adjoint.comp b.symm.toLinearMap,fun x => b.apply_symm_apply x,?_,?_⟩
  case refine_2 =>
    intro x y hy
    simp [LinearMap.adjoint_inner_left, hy]
  intro x
  obtain ⟨y,rfl⟩ := b.surjective x
  change ‖J.adjoint (b.symm (b y))‖ ≤ 2 / s * ‖B y‖
  rw [b.symm_apply_apply]
  by_cases hy : y = 0
  · simp [hy]
  have h₁ : s / 2 * ‖J.adjoint y‖ ≤ ‖B y‖ := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hy)
    calc
      _ = s / 2 * ‖y‖ * ‖J.adjoint y‖ := by ring
      _ ≤ ‖J.adjoint y‖ * ‖J.adjoint y‖ := mul_le_mul_of_nonneg_right (h y) (norm_nonneg _)
      _ ≤ _ := by rw [← sq, he]; exact real_inner_le_norm _ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith

variable [DecidableEq ι] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
private theorem eval_act (C : Matrix κ ι ℝ) (x : Vec ι) (i : κ) :
    C.toEuclideanLin x i = ∑ j, C i j * x j := rfl

omit [DecidableEq κ] in
private theorem norm_act_sq (C : Matrix κ ι ℝ) (x : Vec ι) :
    ‖C.toEuclideanLin x‖^2 ≤ (∑ i, ∑ j, (C i j)^2) * ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  simp only [eval_act, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ (C i) (fun j => x j)

omit [DecidableEq κ] in
private theorem dot_sym (R : Matrix ι ι ℝ) (x : Vec ι) :
    ⟪R.toEuclideanLin x,x⟫ = ∑ i, ∑ j, R i j * x j * x i := by
  simp only [PiLp.inner_apply, Real.inner_apply, eval_act, Finset.sum_mul]

private theorem row_lower (R : Matrix ι ι ℝ) {b : ℝ}
    (hs : Rᵀ = R) (hb : ∀ i, ∑ j, |R i j| ≤ b) (x : Vec ι) :
    -(b * ‖x‖^2) ≤ ⟪R.toEuclideanLin x,x⟫ := by
  have hup : (∑ i, ∑ j, |R i j| * (x i)^2) ≤ b * ‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_mul, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)
  have hup' : (∑ i, ∑ j, |R i j| * (x j)^2) ≤ b * ‖x‖^2 := by
    rw [Finset.sum_comm]
    have he (i j : ι) : R j i = R i j := congrArg (fun T : Matrix ι ι ℝ => T i j) hs
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [he i j])) hup
  have hlow : (∑ i, ∑ j, (- (|R i j| * (x i)^2) - |R i j| * (x j)^2)) ≤
      ∑ i, ∑ j, 2 * (R i j * x j * x i) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rcases le_total 0 (R i j) with h | h
    · rw [abs_of_nonneg h]
      nlinarith [mul_nonneg h (sq_nonneg (x i + x j))]
    · rw [abs_of_nonpos h]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x i - x j))]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at hlow
  rw [dot_sym]
  linarith

private theorem gram_eq (C : Matrix ι κ ℝ) (x : Vec ι) :
    ⟪(C*Cᵀ).toEuclideanLin x,x⟫ = ‖Cᵀ.toEuclideanLin x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← conjTranspose_eq_transpose_of_trivial C,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  rw [← toEuclideanLin_conjTranspose_eq_adjoint]

/-- Scaled Cholesky residual of the rounded rectangular Jacobian. -/
def gramError (d : ℝ) (C : Matrix ι κ ℝ) (T : Matrix ι ι ℝ) :=
  C*Cᵀ - (5*d/16) • (1 : Matrix ι ι ℝ) - T*Tᵀ

theorem grid_lower {d : ℝ} (hd : 0 ≤ d) (C : Matrix ι κ ℝ) (T : Matrix ι ι ℝ)
    (hT : ∀ i, ∑ j, |gramError d C T i j| ≤ d/32) (x : Vec ι) :
    33/64 * Real.sqrt d * ‖x‖ ≤ ‖Cᵀ.toEuclideanLin x‖ := by
  have h := row_lower (gramError d C T) (by simp [gramError]) hT x
  unfold gramError at h
  rw [map_sub, map_sub, map_smul, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, inner_sub_left, inner_sub_left, real_inner_smul_left,
    gram_eq, gram_eq, show (1 : Matrix ι ι ℝ).toEuclideanLin x = x by
      simp [toEuclideanLin], real_inner_self_eq_norm_sq] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, mul_pow, Real.sq_sqrt hd]
  nlinarith [mul_nonneg hd (sq_nonneg ‖x‖), sq_nonneg ‖Tᵀ.toEuclideanLin x‖]

theorem jacobian_lower {d : ℝ} (hd : 0 ≤ d) (J C : Matrix ι κ ℝ) (T : Matrix ι ι ℝ)
    (hT : ∀ i, ∑ j, |gramError d C T i j| ≤ d/32)
    (hCJ : (∑ i, ∑ j, (C i j - J i j)^2) ≤ d/4096) (x : Vec ι) :
    Real.sqrt d / 2 * ‖x‖ ≤ ‖J.toEuclideanLin.adjoint x‖ := by
  have h := grid_lower hd C T hT x
  have he : ‖(Cᵀ-Jᵀ).toEuclideanLin x‖ ≤ Real.sqrt d / 64 * ‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (norm_act_sq _ _).trans ?_
    rw [mul_pow, div_pow, Real.sq_sqrt hd, Finset.sum_comm]
    simpa only [Matrix.sub_apply, Matrix.transpose_apply, show (64:ℝ)^2 = 4096 by norm_num]
      using mul_le_mul_of_nonneg_right hCJ (sq_nonneg ‖x‖)
  rw [map_sub, LinearMap.sub_apply] at he
  rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
  linarith [norm_sub_norm_le (Cᵀ.toEuclideanLin x) (Jᵀ.toEuclideanLin x)]

end Gram


section Certificate
variable {G κ ι : Type*} [Fintype G] [AddCommGroup G] [Fintype κ] [Fintype ι]

private theorem L_add {τ : Type*} [Fintype τ] (z : τ → ℂ) (u : Equiv.Perm τ) (x y : Vec τ) :
    L z u (x + y) = L z u x + L z u y := by
  unfold L
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.add_apply, Complex.ofReal_sub, Complex.ofReal_add]
  ring

private theorem L_smul {τ : Type*} [Fintype τ] (z : τ → ℂ) (u : Equiv.Perm τ) (r : ℝ) (x : Vec τ) :
    L z u (r • x) = r • L z u x := by
  unfold L
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_sub,
    Complex.ofReal_mul]
  ring

def linearization (w : Readout G ι) (e : Layout G κ) (z : G ⊕ G → ℂ) : Vec κ →ₗ[ℝ] Vec ι where
  toFun := linearPart w e z
  map_add' x y := by
    ext i
    simp [linearPart, L_add]
  map_smul' r x := by
    ext i
    simp only [linearPart, map_smul, L_smul, RingHom.id_apply, PiLp.smul_apply]

variable [DecidableEq ι] [DecidableEq κ]
open Matrix

def jacobian (w : Readout G ι) (e : Layout G κ) (z : G ⊕ G → ℂ) : Matrix ι κ ℝ :=
  Matrix.toEuclideanLin.symm (linearization w e z)

/-- All numerical hypotheses in this implication are finite, real inequalities.
No matrix inverse is trusted. The checker scales both C and T by 2^16. -/
theorem frame_of_gram_certificate [DecidableEq G] {a b : G → ℂ} (h : Admissible a b)
    (w : Readout G ι) (e : Layout G κ) (hc : Fintype.card ι ≤ Fintype.card G)
    (h0 : ∀ i, |w.projection i (corr a b (w.shift i))| ≤ 1 / 1024)
    (C : Matrix ι κ ℝ) (T : Matrix ι ι ℝ)
    (hT : ∀ i, ∑ j, |gramError (Fintype.card G) C T i j| ≤ (Fintype.card G : ℝ)/32)
    (hCJ : (∑ i, ∑ j, (C i j - jacobian w e (Sum.elim a b) i j)^2) ≤
      (Fintype.card G : ℝ)/4096) : ExistsETF (Fintype.card G) := by
  have hd : 0 < (Fintype.card G : ℝ) := by positivity
  have hlow := jacobian_lower hd.le _ C T hT hCJ
  obtain ⟨P,hi,hp,_⟩ := right_inverse _ (Real.sqrt_pos.mpr hd) hlow
  apply frame_of_right_inverse h w e hc h0 P _ hp
  intro x
  unfold jacobian at hi
  rw [LinearEquiv.apply_symm_apply] at hi
  exact hi x

omit [Fintype ι] [DecidableEq ι] in
theorem jacobian_entry (w : Readout G ι) (e : Layout G κ) (z : G ⊕ G → ℂ) (i : ι) (j : κ) :
    jacobian w e z i j = linearPart w e z (EuclideanSpace.single j 1) i := by
  have h : (jacobian w e z).toEuclideanLin (EuclideanSpace.single j 1) =
      linearPart w e z (EuclideanSpace.single j 1) := by
    rw [jacobian, LinearEquiv.apply_symm_apply]
    rfl
  rw [← h, eval_act]
  simp [EuclideanSpace.single, PiLp.single_apply]

/-- The pointwise grid criterion used after rounding each entry of the
Jacobian. C and T are expressed as real numbers, after dividing by the grid. -/
theorem frame_of_grid [DecidableEq G] {a b : G → ℂ} (h : Admissible a b)
    (w : Readout G ι) (e : Layout G κ) (hc : Fintype.card ι ≤ Fintype.card G)
    (h0 : ∀ i, |w.projection i (corr a b (w.shift i))| ≤ 1 / 1024)
    (C : Matrix ι κ ℝ) (T : Matrix ι ι ℝ)
    (hT : ∀ i, ∑ j, |gramError (Fintype.card G) C T i j| ≤ (Fintype.card G : ℝ)/32)
    (S : ℝ) (hS : 0 < S)
    (hn : 4096 * (Fintype.card ι : ℝ) * Fintype.card κ ≤ Fintype.card G * S^2)
    (hCJ : ∀ i j, |C i j - linearPart w e (Sum.elim a b) (EuclideanSpace.single j 1) i|
      ≤ 1/S) : ExistsETF (Fintype.card G) := by
  apply frame_of_gram_certificate h w e hc h0 C T hT
  calc
    _ ≤ ∑ _i : ι, ∑ _j : κ, (1/S)^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [jacobian_entry, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hCJ i j) _
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
      linarith

end Certificate

section Patch
open scoped RealInnerProductSpace
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (f : Vec κ → Vec ι) (J : Vec κ →ₗ[ℝ] Vec ι)
  (P : Vec ι →ₗ[ℝ] Vec κ) {s : ℝ} (hs : 0 < s)
  (hi : ∀ x, J (P x) = x) (hp : ∀ x, ‖P x‖ ≤ 2/s * ‖x‖)
  (horth : ∀ x y, J y = 0 → ⟪P x,y⟫ = 0)
  (he : ∀ x y, ‖f x - f y - J (x-y)‖ ≤ 16*s * (‖x‖ + ‖y‖) * ‖x-y‖)

include hs hp in
private theorem patch_norm {z : Vec κ} (hz : ‖z‖ ≤ 1/256)
    {x : Vec ι} (hx : ‖x‖ ≤ s/512) : ‖z + P x‖ ≤ 1/128 := by
  refine (norm_add_le _ _).trans ((add_le_add hz (hp x)).trans ?_)
  apply (add_le_add_right (mul_le_mul_of_nonneg_left hx (show 0 ≤ 2/s by positivity)) _).trans
  field_simp
  linarith

include hs hi hp he in
theorem patch_exists (hf : ‖f 0‖ ≤ s/1024)
    {z : Vec κ} (hz : ‖z‖ ≤ 1/256) (hker : J z = 0) :
    ∃ x, ‖x‖ ≤ s/512 ∧ f (z + P x) = 0 := by
  let T (x : Vec ι) := x - f (z + P x)
  have hm : Set.MapsTo T (closedBall 0 (s/512)) (closedBall 0 (s/512)) := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    let u := z + P x
    have hu : ‖u‖ ≤ 1/128 := patch_norm P hs hp hz hx
    have h := he u 0
    rw [sub_zero, norm_zero, add_zero, show J u = x by simp [u,hker,hi]] at h
    have h' : ‖f u - f 0 - x‖ ≤ 16 * s * (1/128) * (1/128) := by
      refine h.trans ?_
      gcongr
    rw [show T x = - (f u - f 0 - x) - f 0 by change x - f u = _; abel]
    apply (norm_sub_le _ _).trans
    rw [norm_neg]
    linarith
  have hl : LipschitzOnWith (1/2 : ℝ≥0) T (closedBall 0 (s/512)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [mem_closedBall_zero_iff] at hx hy
    have hu := patch_norm P hs hp hz hx
    have hv := patch_norm P hs hp hz hy
    have h := he (z + P x) (z + P y)
    rw [add_sub_add_left_eq_sub, ← map_sub, hi] at h
    rw [dist_eq_norm, dist_eq_norm, show T x - T y =
        -(f (z+P x) - f (z+P y) - (x-y)) by unfold T; abel, norm_neg]
    apply h.trans
    calc
      _ ≤ 16*s * (1/128 + 1/128) * ((2/s)*‖x-y‖) := by gcongr; apply hp
      _ = _ := by push_cast; field_simp; ring
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hm
    (show ContractingWith (1/2 : ℝ≥0) _ from ⟨by norm_num, hl.mapsToRestrict hm⟩)
    (show (0 : Vec ι) ∈ closedBall 0 (s/512) by
      rw [mem_closedBall_zero_iff, norm_zero]
      positivity) (edist_ne_top _ _)
  refine ⟨x,mem_closedBall_zero_iff.mp hx,?_⟩
  change x - f (z + P x) = x at hfix
  exact sub_eq_self.mp hfix

include hs hi hp horth he in
theorem patch_distortion {z w : Vec κ} (hz : ‖z‖ ≤ 1/256) (hw : ‖w‖ ≤ 1/256)
    (hzk : J z = 0) (hwk : J w = 0)
    {x y : Vec ι} (hx : ‖x‖ ≤ s/512) (hy : ‖y‖ ≤ s/512)
    (hx' : f (z + P x) = 0) (hy' : f (w + P y) = 0) :
    ‖x-y‖ ≤ s/2 * ‖z-w‖ ∧ ‖z-w‖ ≤ ‖z + P x - (w + P y)‖ ∧
    ‖z + P x - (w + P y)‖ ≤ Real.sqrt (4/3) * ‖z-w‖ := by
  have hu := patch_norm P hs hp hz hx
  have hv := patch_norm P hs hp hw hy
  have h := he (z+P x) (w+P y)
  have hdiff : z + P x - (w + P y) = P (x-y) + (z-w) := by rw [map_sub]; abel
  rw [hx', hy', hdiff, map_add, hi, map_sub J, hzk, hwk, sub_zero, add_zero, zero_sub,
    norm_neg] at h
  have h1 : ‖x-y‖ ≤ s/2 * ‖z-w‖ := by
    have hh : ‖x-y‖ ≤ 16*s*(1/128+1/128) * ((2/s)*‖x-y‖ + ‖z-w‖) := by
      refine h.trans ?_
      apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
      · gcongr
      · exact (norm_add_le _ _).trans (add_le_add_left (hp _) _)
    field_simp at hh
    linarith
  have h2 : ‖P (x-y)‖ ≤ ‖P (x-y) + (z-w)‖ / 2 := by
    have h' : ‖x-y‖ ≤ 16*s*(1/128+1/128) * ‖P (x-y) + (z-w)‖ := h.trans (by gcongr)
    apply (hp _).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    linarith
  have hh := norm_add_sq_real (P (x-y)) (z-w)
  rw [horth _ _ (by simp [hzk,hwk]), mul_zero, add_zero] at hh
  rw [hdiff]
  refine ⟨h1, le_of_sq_le_sq ?_ (norm_nonneg _), le_of_sq_le_sq ?_ (by positivity)⟩
  · rw [hh]; exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [mul_pow,Real.sq_sqrt (by norm_num)]
    linarith [pow_le_pow_left₀ (norm_nonneg _) h2 2]

end Patch

section PatchCertificate
open Matrix
open scoped RealInnerProductSpace
variable {G κ ι : Type*} [Fintype G] [AddCommGroup G] [Fintype κ] [Fintype ι]
  [DecidableEq ι] [DecidableEq κ]

/-- The same finite inequalities certify a family parametrized by a ball
in the kernel of J. The bound is on the free real parameters. -/
theorem patch_of_gram_certificate {a b : G → ℂ} (h : Admissible a b)
    (w : Readout G ι) (e : Layout G κ) (hc : Fintype.card ι ≤ Fintype.card G)
    (h0 : ∀ i, |w.projection i (corr a b (w.shift i))| ≤ 1 / 1024)
    (C : Matrix ι κ ℝ) (T : Matrix ι ι ℝ)
    (hT : ∀ i, ∑ j, |gramError (Fintype.card G) C T i j| ≤ (Fintype.card G : ℝ)/32)
    (hCJ : (∑ i, ∑ j, (C i j - jacobian w e (Sum.elim a b) i j)^2) ≤
      (Fintype.card G : ℝ)/4096) :
    let J := linearization w e (Sum.elim a b)
    let f := residual w e (Sum.elim a b)
    let s := Real.sqrt (Fintype.card G)
    ∃ P : Vec ι →ₗ[ℝ] Vec κ, (∀ x, J (P x) = x) ∧ (∀ x, ‖P x‖ ≤ 2 / s * ‖x‖) ∧
      (∀ z, ‖z‖ ≤ 1/256 → J z = 0 → ∃ x, ‖x‖ ≤ s/512 ∧ f (z + P x) = 0) ∧
      (∀ z r, ‖z‖ ≤ 1/256 → ‖r‖ ≤ 1/256 → J z = 0 → J r = 0 →
        ∀ x y, ‖x‖ ≤ s/512 → ‖y‖ ≤ s/512 → f (z + P x) = 0 → f (r + P y) = 0 →
          ‖x-y‖ ≤ s/2 * ‖z-r‖ ∧ ‖z-r‖ ≤ ‖z + P x - (r + P y)‖ ∧
          ‖z + P x - (r + P y)‖ ≤ Real.sqrt (4/3) * ‖z-r‖) := by
  intro J f s
  have hd : 0 < (Fintype.card G : ℝ) := by positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hd
  have hlow := jacobian_lower hd.le _ C T hT hCJ
  simp only [jacobian, LinearEquiv.apply_symm_apply] at hlow
  obtain ⟨P,hi,hp,horth⟩ := right_inverse J hs hlow
  have hF : ‖f 0‖ ≤ s / 1024 := by
    rw [show s / 1024 = s * (1/1024) by ring]
    apply uniform_bound hs.le (by norm_num) (by
      unfold s
      rw [Real.sq_sqrt hd.le]
      exact_mod_cast hc)
    intro i
    have he (t : G) : R (Sum.elim a b) (perm t) 0 = corr a b t := by
      rw [← phase_corr]
      simp [phaseA, phaseB, corr]
    simpa only [f, residual, map_zero, PiLp.toLp_apply, he] using h0 i
  have he := system_secant w e (Admissible_bound h) hc
  exact ⟨P,hi,hp,fun _ hz hk => patch_exists f J P hs hi hp he hF hz hk,
    fun _ _ hz hr hzk hrk _ _ hx hy hx' hy' =>
      patch_distortion f J P hs hi hp horth he hz hr hzk hrk hx hy hx' hy'⟩

end PatchCertificate


section Cyclic
variable {d : ℕ} [NeZero d]

/-- The output index is a nonzero signed shift. The two signs label the
real and imaginary parts of the same positive shift. -/
abbrev Ind (d : ℕ) := {j : ZMod d // j ≠ 0}

abbrev Half (d : ℕ) := {j : ZMod d // j.val < (-j).val}

abbrev Free (d : ℕ) := Half d ⊕ Ind d

def cyclicReadout (d : ℕ) [NeZero d] : Readout (ZMod d) (Ind d) where
  shift i := if (-i.val).val < i.val.val then -i.val else i.val
  projection i := if (-i.val).val < i.val.val then Complex.imLm else Complex.reLm
  bounded i z := by
    split
    · exact Complex.abs_im_le_norm z
    · exact Complex.abs_re_le_norm z
  separates c hconj hc s hs := by
    have h₁ := hc ⟨s,hs⟩
    have h₂ := hc ⟨-s,neg_ne_zero.mpr hs⟩
    dsimp only at h₁ h₂
    rw [neg_neg] at h₂
    rcases lt_trichotomy (-s).val s.val with h|h|h
    · rw [ite_eq_left h, ite_eq_left h] at h₁
      rw [ite_eq_right (not_lt.mpr h.le), ite_eq_right (not_lt.mpr h.le)] at h₂
      change (c (-s)).im = 0 at h₁
      change (c (-s)).re = 0 at h₂
      rw [hconj, Complex.star_def, Complex.conj_im] at h₁
      rw [hconj, Complex.star_def, Complex.conj_re] at h₂
      exact Complex.ext h₂ (neg_eq_zero.mp h₁)
    · rw [ite_eq_right (not_lt.mpr h.symm.le), ite_eq_right (not_lt.mpr h.symm.le)] at h₁
      have h' := congrArg Complex.im (hconj s)
      rw [ZMod.val_injective d h, Complex.star_def, Complex.conj_im] at h'
      exact Complex.ext h₁ (by simp; linarith)
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_right (not_lt.mpr h.le)] at h₁
      rw [ite_eq_left h, ite_eq_left h] at h₂
      exact Complex.ext h₁ h₂

def leftDir (x : Vec (Free d)) (j : ZMod d) :=
  if hj : j.val < (-j).val then x (.inl ⟨j,hj⟩) else 0

def rightDir (x : Vec (Free d)) (j : ZMod d) :=
  if hj : j ≠ 0 then x (.inr ⟨j,hj⟩) else 0

def inc (x : Vec (Free d)) : Vec (ZMod d ⊕ ZMod d) :=
  WithLp.toLp 2 (Sum.elim (fun j => leftDir x j - leftDir x (-j)) (rightDir x))

theorem energy_inc (x : Vec (Free d)) : ‖inc x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  have h₁ : ∑ j, (leftDir x j)^2 = ∑ i : Half d, (x (.inl i))^2 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j : ZMod d => j.val < (-j).val)]
    conv_rhs => rw [← add_zero (∑ i : Half d, (x (.inl i))^2)]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [leftDir, dite_eq_left i.property]
    · apply Finset.sum_eq_zero
      intro i _
      rw [leftDir, dite_eq_right i.property]
      norm_num
  have h₂ : ∑ j, (rightDir x j)^2 = ∑ i : Ind d, (x (.inr i))^2 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j : ZMod d => j ≠ 0)]
    conv_rhs => rw [← add_zero (∑ i : Ind d, (x (.inr i))^2)]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [rightDir, dite_eq_left i.property]
    · apply Finset.sum_eq_zero
      intro i _
      rw [rightDir, dite_eq_right i.property]
      norm_num
  have h₃ (j : ZMod d) :
      (leftDir x j - leftDir x (-j))^2 = (leftDir x j)^2 + (leftDir x (-j))^2 := by
    by_cases h : j.val < (-j).val
    · have he : leftDir x (-j) = 0 := by simp [leftDir,not_lt.mpr h.le]
      rw [he]; ring
    · have he : leftDir x j = 0 := by simp [leftDir,h]
      rw [he]; ring
  have h₄ : ∑ j, (leftDir x (-j))^2 = ∑ j, (leftDir x j)^2 :=
    Equiv.sum_comp (Equiv.neg _) (fun j => (leftDir x j)^2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num),EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [inc, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs, h₃,
    Finset.sum_add_distrib, h₄, h₁,h₂]
  have h₅ : 0 ≤ ∑ i : Ind d, (x (.inr i))^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

def cyclicLayout (d : ℕ) [NeZero d] : Layout (ZMod d) (Free d) where
  expand := {
    toFun := inc
    map_add' x y := by
      ext j
      cases j <;> simp [inc, leftDir, rightDir] <;> split_ifs <;> ring
    map_smul' r x := by
      ext j
      cases j <;> simp [inc, leftDir, rightDir]
      split_ifs <;> ring
  }
  paired x j := by
    change leftDir x (-j) - leftDir x (- -j) = -(leftDir x j - leftDir x (-j))
    rw [neg_neg, neg_sub]
  energy := energy_inc

/-- Cyclic specialization of the compact certificate, with all phase
indices and conjugate pairings fixed by the dimension alone. -/
theorem cyclic_grid {a b : ZMod d → ℂ} (h : Admissible a b)
    (h0 : ∀ i, |(cyclicReadout d).projection i (corr a b ((cyclicReadout d).shift i))| ≤ 1 / 1024)
    (C : Matrix (Ind d) (Free d) ℝ) (T : Matrix (Ind d) (Ind d) ℝ)
    (hT : ∀ i, ∑ j, |gramError d C T i j| ≤ (d : ℝ)/32)
    (S : ℝ) (hS : 0 < S)
    (hn : 4096 * (Fintype.card (Ind d) : ℝ) * Fintype.card (Free d) ≤ d * S^2)
    (hCJ : ∀ i j, |C i j - linearPart (cyclicReadout d) (cyclicLayout d) (Sum.elim a b)
      (EuclideanSpace.single j 1) i| ≤ 1/S) : ExistsETF d := by
  have hcard : Fintype.card (Ind d) ≤ Fintype.card (ZMod d) := Fintype.card_subtype_le _
  simpa [ZMod.card] using frame_of_grid h (cyclicReadout d) (cyclicLayout d) hcard h0 C T
    (by simpa only [ZMod.card] using hT) S hS (by simpa only [ZMod.card] using hn) hCJ

end Cyclic
end FR09.Cert

/-! A concrete replay of the d=3 row with the actual 16-bit grid matrices. -/
open FR09 FR09.Cert
open Matrix
namespace FR09.Cert.CheckThree

abbrev X := ZMod 3

def pos : Ind 3 := ⟨1,by decide⟩
def neg : Ind 3 := ⟨2,by decide⟩
def a1 : Free 3 := Sum.inl ⟨1,by decide⟩
def b1 : Free 3 := Sum.inr pos
def b2 : Free 3 := Sum.inr neg

theorem ind_cases : ∀ i : Ind 3, i = pos ∨ i = neg := by decide
theorem free_cases : ∀ j : Free 3, j = a1 ∨ j = b1 ∨ j = b2 := by decide
theorem card_ind : Fintype.card (Ind 3) = 2 := by decide
theorem card_free : Fintype.card (Free 3) = 3 := by decide

theorem sum_three {M : Type*} [AddCommMonoid M] (f : X → M) :
    ∑ i, f i = f 0 + f 1 + f 2 := by
  have hu : (Finset.univ : Finset X) = {0,1,2} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

theorem sum_ind {M : Type*} [AddCommMonoid M] (f : Ind 3 → M) :
    ∑ i, f i = f pos + f neg := by
  have hu : (Finset.univ : Finset (Ind 3)) = {pos,neg} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_singleton]

theorem sum_free {M : Type*} [AddCommMonoid M] (f : Free 3 → M) :
    ∑ i, f i = f a1 + f b1 + f b2 := by
  have hu : (Finset.univ : Finset (Free 3)) = {a1,b1,b2} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

def a : X → ℂ := fun i => if i = 0 then 0 else if i = 1 then
  -q (-1952112/4194304) else star (-q (-1952112/4194304))
def b : X → ℂ := fun i => if i = 0 then 1 else if i = 1 then
  q (-1952112/4194304) else q (3529882/4194304)

theorem adm : Admissible a b where
  zero := by simp [a]
  reflection := by
    intro j
    rcases (show ∀ i : X, i = 0 ∨ i = 1 ∨ i = 2 by decide) j with rfl|rfl|rfl <;>
      simp [a, show (-1 : X) = 2 by decide, show (-2 : X) = 1 by decide, show (2 : X) ≠ 1 by decide,
        show (2 : X) ≠ 0 by decide]
  unitA j hj := by simp [a,hj]; split <;> simp
  unitB j := by unfold b; split_ifs <;> simp

def C : Matrix (Ind 3) (Free 3) ℝ :=
  Matrix.of fun i j => (if i = pos then
    if j = a1 then 258293 else if j = b1 then 200568 else -229431
    else if j = a1 then -44767 else if j = b1 then -168796 else 106781) / 65536

def T : Matrix (Ind 3) (Ind 3) ℝ :=
  Matrix.of fun i j => (if i = pos then (if j = pos then 394404 else 0)
    else if j = pos then -177272 else 80289) / 65536

theorem residual_bound : ∀ i, |(cyclicReadout 3).projection i
    (corr a b ((cyclicReadout 3).shift i))| ≤ 1 / 1024 := by
  intro i
  rcases ind_cases i with rfl|rfl
  · change |(corr a b 1).re| ≤ 1/1024
    rw [corr, sum_three, show (1:X)+1 = 2 by decide, show (2:X)+1 = 0 by decide]
    norm_num [a,b,q,Complex.star_def,Complex.div_re,Complex.div_im,Complex.normSq_apply,
      show (2:X) ≠ 1 by decide,
      show (2:X) ≠ 0 by decide]
  · change |(corr a b 1).im| ≤ 1/1024
    rw [corr, sum_three, show (1:X)+1 = 2 by decide, show (2:X)+1 = 0 by decide]
    norm_num [a,b,q,Complex.star_def,Complex.div_re,Complex.div_im,Complex.normSq_apply,
      show (2:X) ≠ 1 by decide,
      show (2:X) ≠ 0 by decide]

theorem gram_bound : ∀ i, ∑ j, |gramError 3 C T i j| ≤ (3 : ℝ)/32 := by
  intro i
  rcases ind_cases i with rfl | rfl <;>
   simp only [gramError, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
     sum_ind, sum_free, Matrix.transpose_apply] <;>
   norm_num [C,T,show pos ≠ neg by decide,show neg ≠ pos by decide,
     show b1 ≠ a1 by decide,show b2 ≠ a1 by decide,show b2 ≠ b1 by decide]


theorem lin_entry (j : Free 3) :
    L (Sum.elim a b) (perm (1:X))
      ((cyclicLayout 3).expand (EuclideanSpace.single j 1)) =
      (a 1 * star (a 2)) * (2*Complex.I*(↑((if a1 = j then (1:ℝ) else 0) -
        (-(if a1 = j then (1:ℝ) else 0))) : ℂ)) +
      ((b 0 * star (b 1)) * (2*Complex.I*(↑(0 - (if b1 = j then (1:ℝ) else 0)) : ℂ)) +
        (b 1 * star (b 2)) * (2*Complex.I*(↑((if b1 = j then (1:ℝ) else 0) -
          (if b2 = j then (1:ℝ) else 0)) : ℂ)) +
        (b 2 * star (b 0)) * (2*Complex.I*(↑((if b2 = j then (1:ℝ) else 0) - 0) : ℂ))) := by
  let x := (cyclicLayout 3).expand (EuclideanSpace.single j 1)
  have e1 : x (.inl 1) = if a1 = j then 1 else 0 := by
    change leftDir (EuclideanSpace.single j 1) 1 - leftDir (EuclideanSpace.single j 1) (-1) = _
    have h1 : (1:X).val < (-(1:X)).val := by decide
    have h2 : ¬ (-(1:X)).val < (- -(1:X)).val := by decide
    rw [leftDir, leftDir, dite_eq_left h1, dite_eq_right h2, EuclideanSpace.single, PiLp.single_apply]
    change (if a1 = j then (1:ℝ) else 0) - 0 = _
    rw [sub_zero]
  have e2 : x (.inl 2) = -(if a1 = j then 1 else 0) := by
    exact ((cyclicLayout 3).paired (EuclideanSpace.single j 1) 1).trans (congrArg Neg.neg e1)
  have e3 : x (.inr 0) = 0 := rfl
  have e4 : x (.inr 1) = if b1 = j then 1 else 0 := by
    change rightDir (EuclideanSpace.single j 1) 1 = _
    rw [rightDir, dite_eq_left (by decide), EuclideanSpace.single, PiLp.single_apply]
    rfl
  have e5 : x (.inr 2) = if b2 = j then 1 else 0 := by
    change rightDir (EuclideanSpace.single j 1) 2 = _
    rw [rightDir, dite_eq_left (by decide), EuclideanSpace.single, PiLp.single_apply]
    rfl
  unfold x at e1 e2 e3 e4 e5
  rw [L, Fintype.sum_sum_type, sum_three, sum_three]
  simp only [perm,Equiv.sumCongr_apply, Sum.map_inl,Sum.map_inr,Equiv.coe_addRight,
    Sum.elim_inl,Sum.elim_inr,zero_add,show (1:X)+1 = 2 by decide, show (2:X)+1 = 0 by decide,
    e1,e2,e3,e4,e5, show a 0 = 0 by simp [a],star_zero,mul_zero,zero_mul,add_zero]

set_option maxHeartbeats 1000000 in
theorem jac_bound : ∀ i j, |C i j - linearPart (cyclicReadout 3) (cyclicLayout 3)
    (Sum.elim a b) (EuclideanSpace.single j 1) i| ≤ 1/(65536 : ℝ) := by
  intro i j
  rcases ind_cases i with rfl | rfl
  case' inl =>
    change |C pos j - (L (Sum.elim a b) (perm (1:X))
      ((cyclicLayout 3).expand (EuclideanSpace.single j 1))).re| ≤ _
    rw [lin_entry]
  case' inr =>
    change |C neg j - (L (Sum.elim a b) (perm (1:X))
      ((cyclicLayout 3).expand (EuclideanSpace.single j 1))).im| ≤ _
    rw [lin_entry]
  all_goals
    rcases free_cases j with rfl|rfl|rfl <;>
     norm_num +decide [C,a,b,q,Complex.star_def,Complex.div_re,Complex.div_im,Complex.normSq_apply]


/-- The row d=3 of computation/data/base.txt, verified directly using the grid theorem. -/
theorem grid_three : ExistsETF 3 :=
  cyclic_grid adm residual_bound C T gram_bound 65536 (by norm_num)
    (by rw [card_ind,card_free]; norm_num) jac_bound

end FR09.Cert.CheckThree

/-! The second row needed to cover the small base file. -/
namespace FR09.Cert.CheckTwo

abbrev X := ZMod 2

def pos : Ind 2 := ⟨1,by decide⟩
def b1 : Free 2 := Sum.inr pos

theorem ind_case : ∀ i : Ind 2, i = pos := by decide
theorem free_case : ∀ j : Free 2, j = b1 := by decide
theorem card_ind : Fintype.card (Ind 2) = 1 := by decide
theorem card_free : Fintype.card (Free 2) = 1 := by decide

theorem sum_two {M : Type*} [AddCommMonoid M] (f : X → M) :
    ∑ i, f i = f 0 + f 1 := by
  have hu : (Finset.univ : Finset X) = {0,1} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_singleton]

theorem sum_ind {M : Type*} [AddCommMonoid M] (f : Ind 2 → M) :
    ∑ i, f i = f pos := by
  have hu : (Finset.univ : Finset (Ind 2)) = {pos} := by decide
  rw [hu, Finset.sum_singleton]

theorem sum_free {M : Type*} [AddCommMonoid M] (f : Free 2 → M) :
    ∑ i, f i = f b1 := by
  have hu : (Finset.univ : Finset (Free 2)) = {b1} := by decide
  rw [hu, Finset.sum_singleton]

def a : X → ℂ := fun i => if i = 0 then 0 else 1
def b : X → ℂ := fun i => if i = 0 then 1 else q (-1)

theorem adm : Admissible a b where
  zero := by simp [a]
  reflection j := by simp [a]
  unitA j hj := by simp [a,hj]
  unitB j := by unfold b; split_ifs <;> simp

def C : Matrix (Ind 2) (Free 2) ℝ :=
  Matrix.of fun _ _ => 262144 / 65536

def T : Matrix (Ind 2) (Ind 2) ℝ :=
  Matrix.of fun _ _ => 256972 / 65536

theorem residual_bound : ∀ i, |(cyclicReadout 2).projection i
    (corr a b ((cyclicReadout 2).shift i))| ≤ 1 / 1024 := by
  intro i
  rw [ind_case i]
  change |(corr a b 1).re| ≤ 1/1024
  rw [corr, sum_two, show (1:X)+1 = 0 by decide]
  norm_num [a,b,q,Complex.star_def,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem gram_bound : ∀ i, ∑ j, |gramError 2 C T i j| ≤ (2 : ℝ)/32 := by
  intro i
  rw [ind_case i]
  simp only [gramError, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
    sum_ind, sum_free, Matrix.transpose_apply]
  norm_num [C,T]

theorem jac_bound : ∀ i j, |C i j - linearPart (cyclicReadout 2) (cyclicLayout 2)
    (Sum.elim a b) (EuclideanSpace.single j 1) i| ≤ 1/(65536 : ℝ) := by
  intro i j
  rw [ind_case i,free_case j]
  change |C pos b1 - (L (Sum.elim a b) (perm (1:X))
    ((cyclicLayout 2).expand (EuclideanSpace.single b1 1))).re| ≤ _
  let x := (cyclicLayout 2).expand (EuclideanSpace.single b1 1)
  have e1 : x (.inr 0) = 0 := rfl
  have e2 : x (.inr 1) = 1 := by
    change rightDir (EuclideanSpace.single b1 1) 1 = _
    rw [rightDir, dite_eq_left (by decide), EuclideanSpace.single, PiLp.single_apply]
    exact ite_eq_left (by decide)
  unfold x at e1 e2
  rw [L, Fintype.sum_sum_type, sum_two, sum_two]
  simp only [perm,Equiv.sumCongr_apply, Sum.map_inl,Sum.map_inr,Equiv.coe_addRight,
    Sum.elim_inl,Sum.elim_inr,zero_add,show (1:X)+1 = 0 by decide,
    e1,e2, show a 0 = 0 by simp [a],star_zero,mul_zero,zero_mul]
  norm_num [C,b,q,Complex.star_def,Complex.div_re,Complex.div_im,Complex.normSq_apply]

/-- The row d=2 of computation/data/base.txt, verified directly using the grid theorem. -/
theorem grid_two : ExistsETF 2 :=
  cyclic_grid adm residual_bound C T gram_bound 65536 (by norm_num)
    (by rw [card_ind,card_free]; norm_num) jac_bound

end FR09.Cert.CheckTwo
