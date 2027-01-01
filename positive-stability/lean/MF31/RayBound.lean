module

public import MF31.Angular

/-!
# A strict angular bound for products

The strict maximum-modulus comparison on both rotated rays gives a
weighted bound on the number of factors near the positive real axis.
Combining it with the corresponding bound for the negative squares
of the reflected roots gives a strict two-thirds bound.
-/

@[expose] public section
namespace MF31.Angular
open MeasureTheory Real ComplexConjugate
noncomputable section

def ray (t x : ℝ) := Complex.exp ((x:ℂ) + t * Complex.I)
def alpha := 2*π/3

theorem norm_ray (t x : ℝ) : ‖ray t x‖ = exp x := by simp [ray,Complex.norm_exp]

private theorem kernel_neg (t x : ℝ) : kernel (-t) (-x) = kernel t x := by
  unfold kernel
  conv_rhs => rw [← Complex.norm_conj]
  simp [← Complex.exp_conj]

private theorem log_ray_lt (b x t r : ℝ) (hr : r < x) :
    log ‖ray b x - ray t r‖ = x - kernel (t-b) (x-r) := by
  have he : ray b x - ray t r = ray b x * (1 - ray (t-b) (r-x)) := by
    rw [mul_sub, mul_one]
    unfold ray
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have hn : 0 < ‖1 - ray (t-b) (r-x)‖ := by
    apply norm_pos_iff.mpr
    intro h
    have hh := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_ray] at hh
    exact (exp_lt_one_iff.mpr (sub_neg.mpr hr)).ne hh.symm
  rw [he,norm_mul,norm_ray,log_mul (exp_pos _).ne' hn.ne',log_exp]
  simp [kernel,ray,abs_of_pos (sub_pos.mpr hr), neg_sub]

private theorem log_ray (b x t r : ℝ) (hr : x ≠ r) :
    log ‖ray b x - ray t r‖ = max x r - kernel (t-b) (x-r) := by
  rcases lt_or_gt_of_ne hr with h|h
  · rw [norm_sub_rev, log_ray_lt _ _ _ _ h, max_eq_right h.le,
      ← neg_sub t b, ← neg_sub x r, kernel_neg]
  rw [log_ray_lt _ _ _ _ h, max_eq_left h.le]

private def gain (alpha t r x : ℝ) :=
  kernel (t-alpha) (x-r) + kernel (t+alpha) (x-r) - 2 * kernel t (x-r)

private theorem gain_integrable (alpha t r : ℝ) : Integrable (gain alpha t r) :=
  (((kernel_int _).comp_sub_right _).add ((kernel_int _).comp_sub_right _)).sub
    (((kernel_int _).comp_sub_right _).const_mul _)

private theorem gain_integral {alpha : ℝ} (ha : 0 < alpha) (hl : alpha ≤ π)
    (t r : ℝ) (ht : |t| ≤ π) :
    (∫ x, gain alpha t r x) = alpha^2 - 2*π * max 0 (alpha - |t|) := by
  have hb := abs_le.mp ht
  have hp : |t+alpha| ≤ 2*π := by rw [abs_le]; constructor <;> linarith
  have hm : |t-alpha| ≤ 2*π := by rw [abs_le]; constructor <;> linarith
  unfold gain
  have hk (u : ℝ) := (kernel_int u).comp_sub_right r
  rw [integral_sub (f := fun x => kernel (t-alpha) (x-r) + kernel (t+alpha) (x-r))
      ((hk _).add (hk _)) ((hk _).const_mul _),
    integral_add (hk _) (hk _), integral_const_mul,
    integral_sub_right_eq_self, integral_sub_right_eq_self, integral_sub_right_eq_self,
    kernel_eval _ hm, kernel_eval _ hp, kernel_eval _ (by linarith)]
  have he : |t-alpha| + |t+alpha| = 2*(|t| + max 0 (alpha - |t|)) := by
    rcases le_total alpha |t| with h|h
    · rw [max_eq_left (sub_nonpos.mpr h)]
      rcases le_total 0 t with h'|h'
      · rw [abs_of_nonneg h'] at h
        rw [abs_of_nonneg h',abs_of_nonneg (sub_nonneg.mpr h),
          abs_of_nonneg (add_nonneg h' ha.le)]
        ring
      rw [abs_of_nonpos h'] at h
      rw [abs_of_nonpos h',abs_of_nonpos (by linarith : t-alpha ≤ 0),
        abs_of_nonpos (by linarith : t+alpha ≤ 0)]
      ring
    rw [max_eq_right (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr (abs_le.mp h).2),
      abs_of_nonneg (by linarith [(abs_le.mp h).1] : 0 ≤ t+alpha)]
    ring
  unfold energy
  linear_combination -π*he

variable {ι : Type} [Fintype ι]

private theorem log_prod (b x : ℝ) (t r : ι → ℝ) (h : ∀ i, x ≠ r i) :
    log ‖∏ i, (ray b x - ray (t i) (r i))‖ =
      ∑ i, (max x (r i) - kernel (t i - b) (x-r i)) := by
  have hn (i : ι) (_ : i ∈ Finset.univ) : ‖ray b x - ray (t i) (r i)‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro he
    have hh := congrArg norm (sub_eq_zero.mp he)
    rw [norm_ray,norm_ray] at hh
    exact h i (exp_injective hh)
  rw [norm_prod,Real.log_prod hn]
  exact Finset.sum_congr rfl fun i _ => log_ray _ _ _ _ (h i)

def PeaksAt (alpha : ℝ) (z : ι → ℂ) : Prop :=
  ∀ b : ℝ, |b| = alpha → ∀ x : ℝ,
    ‖∏ i, (ray b x - z i)‖ < ‖∏ i, (ray 0 x - z i)‖

def Peaks (z : ι → ℂ) := PeaksAt alpha z

private theorem gain_pos {alpha : ℝ} (ha : 0 < alpha) (t r : ι → ℝ) (hp : PeaksAt alpha fun i => ray (t i) (r i))
    (x : ℝ) (h : ∀ i, x ≠ r i) : 0 < ∑ i, gain alpha (t i) (r i) x := by
  have hl (b : ℝ) (hb : |b| = alpha) :
      (∑ i, (max x (r i) - kernel (t i - b) (x-r i))) <
      ∑ i, (max x (r i) - kernel (t i) (x-r i)) := by
    have hn : 0 < ‖∏ i, (ray b x - ray (t i) (r i))‖ := by
      apply norm_pos_iff.mpr
      apply Finset.prod_ne_zero_iff.mpr
      intro i _ he
      have hh := congrArg norm (sub_eq_zero.mp he)
      rw [norm_ray,norm_ray] at hh
      exact h i (exp_injective hh)
    have hh := log_lt_log hn (hp b hb x)
    rw [log_prod b _ t r h,log_prod 0 _ t r h] at hh
    simpa only [sub_zero] using hh
  have h₁ := hl alpha (abs_of_pos ha)
  have h₂ := hl (-alpha) (by rw [abs_neg, abs_of_pos ha])
  simp only [gain, sub_neg_eq_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum] at h₁ h₂ ⊢
  linarith

/-- The strict averaged angular bound for two rays of arbitrary aperture. -/
theorem angular_bound_at {alpha : ℝ} (ha : 0 < alpha) (hl : alpha ≤ π)
    (t r : ι → ℝ) (ht : ∀ i, |t i| ≤ π)
    (hp : PeaksAt alpha fun i => ray (t i) (r i)) :
    0 < ∑ i, (alpha^2 - 2*π * max 0 (alpha - |t i|)) := by
  let f (x : ℝ) := ∑ i, gain alpha (t i) (r i) x
  have hi (i : ι) (_ : i ∈ Finset.univ) := gain_integrable alpha (t i) (r i)
  have hf : Integrable f := integrable_finsetSum _ hi
  have h₀ : ∀ᵐ x, 0 < f x := by
    filter_upwards [ae_all_iff.mpr (fun i => ae_ne (r i))] with x hx
    exact gain_pos ha t r hp x hx
  have hs : Function.support f =ᵐ[volume] Set.univ := by
    filter_upwards [h₀] with x hx
    simp [Function.mem_support,hx.ne']
  have he : 0 < ∫ x, f x := by
    rw [integral_pos_iff_support_of_nonneg_ae (h₀.mono fun _ h => h.le) hf, measure_congr hs]
    simp
  unfold f at he
  rw [integral_finsetSum _ hi] at he
  convert he using 1
  exact Finset.sum_congr rfl fun i _ => (gain_integral ha hl _ _ (ht i)).symm

/-- The aperture used to count unstable pairs. -/
theorem angular_bound (t r : ι → ℝ) (ht : ∀ i, |t i| ≤ π)
    (hp : Peaks fun i => ray (t i) (r i)) :
    0 < ∑ i, (alpha^2 - 2*π * max 0 (alpha - |t i|)) :=
  angular_bound_at (by unfold alpha; positivity) (by unfold alpha; linarith [pi_pos]) t r ht hp

private def doubleAngle (t : ℝ) := if t < 0 then 2*t+π else 2*t-π

private theorem square_ray (t r : ℝ) :
    ray (doubleAngle t) (2*r) = -(ray t r)^2 := by
  have hp : Complex.exp (-(π:ℂ) * Complex.I) = -1 := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp
  unfold doubleAngle ray
  split
  · push_cast
    rw [show 2*(r:ℂ) + (2*t+π)*Complex.I =
      (r+t*Complex.I) + (r+t*Complex.I) + π*Complex.I by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  push_cast
  rw [show 2*(r:ℂ) + (2*t-π)*Complex.I =
    (r+t*Complex.I) + (r+t*Complex.I) + (-π)*Complex.I by ring,
    Complex.exp_add, Complex.exp_add, hp]
  ring

private theorem doubleAngle_bound (t : ℝ) (h : |t| ≤ π) : |doubleAngle t| ≤ π := by
  have hb := abs_le.mp h
  rw [abs_le]
  unfold doubleAngle
  split <;> constructor <;> linarith

private theorem combined (z : ℂ) :
    2*(alpha^2 - 2*π * max 0 (alpha - |z.arg|)) +
      (alpha^2 - 2*π * max 0 (alpha - |doubleAngle z.arg|)) ≤
    (π^2/3) * (4 - (if 0 ≤ z.re then 6 else 0)) := by
  have h : 0 ≤ max 0 (alpha - |z.arg|) := le_max_left _ _
  have h' : 0 ≤ max 0 (alpha - |doubleAngle z.arg|) := le_max_left _ _
  split
  · next hz =>
    have ht := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hz)
    have he : |doubleAngle z.arg| = π - 2 * |z.arg| := by
      unfold doubleAngle
      split
      · next ht' =>
        rw [abs_of_neg ht',abs_of_nonneg (by linarith : 0 ≤ 2*z.arg+π)]
        ring
      · next ht' =>
        rw [abs_of_nonneg (not_lt.mp ht'),abs_of_nonpos (by linarith : 2*z.arg-π ≤ 0)]
        ring
    have hh := le_max_right (0:ℝ) (alpha - |z.arg|)
    have hh' := le_max_right (0:ℝ) (alpha - |doubleAngle z.arg|)
    rw [he] at hh' ⊢
    unfold alpha at hh hh' ⊢
    linarith only [mul_le_mul_of_nonneg_left hh pi_pos.le,
      mul_le_mul_of_nonneg_left hh' pi_pos.le]
  · unfold alpha at h h' ⊢
    linarith only [mul_nonneg pi_pos.le h, mul_nonneg pi_pos.le h']

/-- Count reflected roots in the closed right half-plane with multiplicities.
Here the second product uses the roots obtained by taking negative squares.
The hypotheses are strict modulus bounds on two rays and nonzero roots. -/
theorem count_bound (z : ι → ℂ) (hz : ∀ i, z i ≠ 0)
    (hp : Peaks z) (hq : Peaks fun i => -(z i)^2) :
    3 * (Finset.univ.filter (fun i => 0 ≤ (z i).re)).card < 2 * Fintype.card ι := by
  let r (i : ι) := log ‖z i‖
  let t (i : ι) := (z i).arg
  have hr (i : ι) : ray (t i) (r i) = z i := by
    unfold ray t r
    rw [Complex.exp_add, ← Complex.ofReal_exp, exp_log (norm_pos_iff.mpr (hz i)),
      Complex.norm_mul_exp_arg_mul_I]
  have ht (i : ι) : |t i| ≤ π := Complex.abs_arg_le_pi _
  have h₁ := angular_bound t r ht (by simpa only [hr] using hp)
  have h₂ := angular_bound (fun i => doubleAngle (t i)) (fun i => 2*r i)
    (fun i => doubleAngle_bound _ (ht i)) (by simpa only [square_ray,hr] using hq)
  have h₃ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => combined (z i))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h₃
  have h₄ := (add_pos (mul_pos (by norm_num : (0:ℝ)<2) h₁) h₂).trans_le h₃
  have h₅ := pos_of_mul_pos_right h₄ (by positivity)
  rw [Finset.sum_sub_distrib,← Finset.sum_filter, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul] at h₅
  have h₆ : 3 * ((Finset.univ.filter (fun i => 0 ≤ (z i).re)).card : ℝ) <
      2 * (Fintype.card ι : ℝ) := by linarith only [h₅]
  exact_mod_cast h₆

end
end MF31.Angular
