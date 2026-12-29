module
public import FR09.Orbit

/-!
# Sup-norm certificates for orbit-reduced autocorrelations

The real inputs act on every phase by a linear combination of at most
64 coordinates. The Euclidean estimates of FR09.Contraction control one
complex correlation. For the fixed point problem we use the ordinary
sup norm on Fin k → ℝ.
-/
@[expose] public section
noncomputable section
namespace FR09.Orbit

variable {d k : ℕ} [NeZero d]
  {a b : Group d → ℂ} {A B : Row d k} {s : Fin k → Group d} {im : Fin k → Bool}

private theorem row_bound {c : ℝ} (hc : 0 ≤ c) (hk : k ≤ 64)
    (u : Point k) (hu : ∀ l, |u l| ≤ c) (x : Point k) :
    |∑ l, u l * x l| ≤ 64*c*‖x‖ := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin k, c * ‖x‖ := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hu l) (by simpa using norm_le_pi_norm x l) (abs_nonneg _) hc
    _ = (k : ℝ) * (c * ‖x‖) := by simp
    _ ≤ _ := by
      rw [← mul_assoc]
      gcongr
      exact_mod_cast hk

private def expand (A B : Row d k) (x : Point k) : Cert.Vec (Group d ⊕ Group d) :=
  WithLp.toLp 2 (Sum.elim (fun j => ∑ l, A j l * x l) (fun j => ∑ l, B j l * x l))

omit [NeZero d] in
private theorem expand_sub (A B : Row d k) (x y : Point k) :
    expand A B (x-y) = expand A B x - expand A B y := by
  ext j
  cases j <;> simp [expand,mul_sub,Finset.sum_sub_distrib]

private theorem expand_bound (hd : d ≤ 512) (hk : k ≤ 64)
    (hA : ∀ j l, |A j l| ≤ 100) (hB : ∀ j l, |B j l| ≤ 100) (x : Point k) :
    ‖expand A B x‖ ≤ 204800 * ‖x‖ := by
  have hc : (Fintype.card (Group d ⊕ Group d) : ℝ) ≤ 32^2 := by
    rw [Fintype.card_sum, ZMod.card]
    exact_mod_cast (show d + d ≤ 32^2 by omega)
  rw [show 204800 * ‖x‖ = 32 * (64*100*‖x‖) by ring]
  apply Cert.uniform_bound (by norm_num) (by positivity) hc
  rintro (j|j)
  · exact row_bound (by norm_num) hk _ (hA j) x
  · exact row_bound (by norm_num) hk _ (hB j) x

private theorem linear_single (a : Group d → ℂ) (A : Row d k) (t : Group d) (x : Point k) :
    (∑ j, (a j * star (a (j+t))) * (2*Complex.I *
      (↑((∑ l, A j l * x l) - ∑ l, A (j+t) l * x l) : ℂ))) =
      ∑ l, deriv a A t l * (x l : ℂ) := by
  simp only [deriv, Finset.sum_mul, ← Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

private theorem linear_both (a b : Group d → ℂ) (A B : Row d k) (t : Group d) (x : Point k) :
    Cert.L (Sum.elim a b) (Cert.perm t) (expand A B x) =
      ∑ l, (deriv a A t l + deriv b B t l) * (x l : ℂ) := by
  simp only [Cert.L, Cert.perm, expand, Fintype.sum_sum_type, Equiv.sumCongr_apply, Sum.map_inl,
    Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Equiv.coe_addRight, WithLp.ofLp_toLp]
  rw [linear_single, linear_single]
  simp only [add_mul,Finset.sum_add_distrib]

private theorem part_sub (m : Bool) (u v : ℂ) :
    part m (u-v) = part m u - part m v := by cases m <;> simp [part]

private theorem part_bound (m : Bool) (u : ℂ) : |part m u| ≤ ‖u‖ := by
  cases m
  · exact Complex.abs_re_le_norm u
  · exact Complex.abs_im_le_norm u

private theorem linear_error (hk : k ≤ 64) (hr : Ready a b A B s im)
    (i : Fin k) (x : Point k) :
    |part (im i) (Cert.L (Sum.elim a b) (Cert.perm (s i)) (expand A B x)) - x i| ≤
      (1/4 : ℝ)*‖x‖ := by
  let v := fun l => deriv a A (s i) l + deriv b B (s i) l
  let u := fun l => part (im i) (v l) - (if i = l then 1 else 0)
  have hv : part (im i) (∑ l, v l * (x l : ℂ)) = ∑ l, part (im i) (v l) * x l := by
    cases h : im i <;> simp [part, Complex.re_sum, Complex.im_sum]
  rw [linear_both, hv]
  have hx : (∑ l, part (im i) (v l) * x l) - x i = ∑ l, u l * x l := by
    simp [u,sub_mul,Finset.sum_sub_distrib,ite_mul]
  rw [hx]
  apply (row_bound (by norm_num) hk u (hr.2.2.2.2.2 i) x).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  norm_num

private def equations (a b : Group d → ℂ) (A B : Row d k) (s : Fin k → Group d)
    (im : Fin k → Bool) (x : Point k) : Point k :=
  fun i => part (im i) (corr (step a A x) (step b B x) (s i))

private theorem zero_bound (hr : Ready a b A B s im) :
    ‖equations a b A B s im 0‖ ≤ (1 / 10^18 : ℝ) / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have ha : step a A 0 = a := by ext; simp [step]
  have hb : step b B 0 = b := by ext; simp [step]
  unfold equations
  rw [ha,hb,Real.norm_eq_abs]
  exact (hr.2.2.2.2.1 i).trans (by norm_num)

/-- The nonlinear contribution is below one quarter of the sup-norm difference. -/
private theorem nonlinear_error (hd : d ≤ 512) (hk : k ≤ 64) (hr : Ready a b A B s im)
    (i : Fin k) (x y : Point k) (hx : ‖x‖ ≤ 1 / 10^18) (hy : ‖y‖ ≤ 1 / 10^18) :
    |equations a b A B s im x i - equations a b A B s im y i -
        part (im i) (Cert.L (Sum.elim a b) (Cert.perm (s i)) (expand A B (x-y)))| ≤
      (1/4 : ℝ)*‖x-y‖ := by
  have he (u : Point k) : corr (step a A u) (step b B u) (s i) =
      Cert.R (Sum.elim a b) (Cert.perm (s i)) (expand A B u) :=
    Cert.phase_corr a b (expand A B u) (s i)
  unfold equations
  rw [he,he,← part_sub,← part_sub,expand_sub]
  apply (part_bound _ _).trans
  have h := Cert.R_secant (Cert.Admissible_bound hr.1) (Cert.perm (s i))
    (expand A B x) (expand A B y)
  apply h.trans
  rw [← expand_sub]
  have hb := expand_bound hd hk hr.2.2.1 hr.2.2.2.1
  calc
    _ ≤ 8 * (204800 * (1 / 10^18) + 204800 * (1 / 10^18)) * (204800 * ‖x-y‖) := by
      gcongr
      · exact (hb x).trans (by gcongr)
      · exact (hb y).trans (by gcongr)
      · exact hb (x-y)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)

private theorem secant (hd : d ≤ 512) (hk : k ≤ 64) (hr : Ready a b A B s im)
    (x y : Point k) (hx : ‖x‖ ≤ 1 / 10^18) (hy : ‖y‖ ≤ 1 / 10^18) :
    ‖equations a b A B s im x - equations a b A B s im y - (x-y)‖ ≤
      (1/2 : ℝ)*‖x-y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs]
  have h₁ := nonlinear_error hd hk hr i x y hx hy
  have h₂ := linear_error hk hr i (x-y)
  rw [← sub_add_sub_cancel _ (part (im i) (Cert.L (Sum.elim a b) (Cert.perm (s i))
    (expand A B (x-y)))) _]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (by linarith))

private theorem step_admissible (hr : Ready a b A B s im) (x : Point k) :
    Admissible (step a A x) (step b B x) where
  zero := by simp [step, hr.1.zero]
  reflection j := by simp [step, hr.1.reflection, hr.2.1, neg_mul, Finset.sum_neg_distrib]
  unitA j hj := by simp [step,hr.1.unitA j hj]
  unitB j := by simp [step,hr.1.unitB]

/-- The finite orbit certificate implies exact existence of a redundancy-two ETF. -/
theorem frame (hd : d ≤ 512) (hk : k ≤ 64) (hr : Ready a b A B s im)
    (hc : Covers a b A B s im) : ExistsETF d := by
  obtain ⟨x,_,hx⟩ := Cert.zero_of_secant (equations a b A B s im)
    (1/10^18) (by positivity) (zero_bound hr) (secant hd hk hr)
  have hzero := hc x (fun i => congrFun hx i)
  have ha := step_admissible hr x
  suffices ExistsETF (Fintype.card (Group d)) by simpa [Group] using this
  apply complementary_frame ha
  intro t
  by_cases ht : t = 0
  · simpa [ht] using Cert.corr_zero ha
  rw [ite_eq_right ht]
  exact hzero t ht

end FR09.Orbit
