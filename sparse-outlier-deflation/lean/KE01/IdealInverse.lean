import KE01.PackedInput

/-! # Exact Newton–Schulz iteration for the small positive definite core

All spectral estimates concern the exact reference sequence only.
Entrywise rounding errors are treated separately. -/

noncomputable section
open Matrix Finset
namespace KE01.Quadratic
open Radix (bound bound_one bound_pos bound_add Entry sq_entry)
open Power (coeff coeff_len coeff_apply eigen_unit)
variable {r p : ℕ} {K : Mat r}

def rate (p : ℕ) : ℝ := (Radix.bound (4*p))⁻¹

def ideal (K : Mat r) (p : ℕ) : ℕ → Mat r
  | 0 => rate p • 1
  | i+1 =>
    let X := ideal K p i
    X + X - X * (K * X)

private theorem scaled_spectrum (hr : r ≤ 2^p) (hK : K.PosDef) (hb : Entry K p)
    (hl : ∀ x, (bound p)⁻¹ * len2 x ≤ x ⬝ᵥ (K *ᵥ x)) (j : Fin r) :
    (bound (5*p))⁻¹ ≤ rate p * hK.isHermitian.eigenvalues j ∧
      rate p * hK.isHermitian.eigenvalues j ≤ 1 := by
  let v := (hK.isHermitian.eigenvectorBasis j).ofLp
  have hv : len2 v = 1 := eigen_unit hK j
  have hj : v ⬝ᵥ (K *ᵥ v) = hK.isHermitian.eigenvalues j := by
    have he : K *ᵥ v = hK.isHermitian.eigenvalues j • v :=
      hK.isHermitian.mulVec_eigenvectorBasis j
    rw [he, dotProduct_smul, smul_eq_mul, show v ⬝ᵥ v = 1 from hv, mul_one]
  constructor
  · have h := hl v
    rw [hv,mul_one,hj] at h
    rw [show 5*p=4*p+p by omega, bound_add, mul_inv]
    exact mul_le_mul_of_nonneg_left h (inv_pos.mpr (bound_pos _)).le
  · have hv' (a : Fin r) : |v a| ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      rw [sq_abs,one_pow,← hv]
      exact sq_entry _ _
    have hr' : (r : ℝ) ≤ bound p := by unfold bound; exact_mod_cast hr
    have hw (a : Fin r) : |(K *ᵥ v) a| ≤ r * bound p := by
      refine Radix.sum_abs (v := fun b => K a b * v b) fun b => ?_
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul (hb a b) (hv' b) (abs_nonneg _) (bound_pos _).le
    have hn : |v ⬝ᵥ (K *ᵥ v)| ≤ r * (r * bound p) := by
      refine Radix.sum_abs (v := fun a => v a * (K *ᵥ v) a) fun a => ?_
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hv' a) (hw a) (abs_nonneg _) zero_le_one
    rw [rate, inv_mul_le_iff₀ (bound_pos _), mul_one, ← hj]
    refine ((le_abs_self _).trans hn).trans ?_
    calc
      _ ≤ bound p * (bound p * bound p) := by
        have := bound_pos p
        gcongr
      _ = bound (p+(p+p)) := by simp only [bound_add]
      _ ≤ bound (4*p) := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)

/-- In the eigenbasis of K, the residual is squared by each iteration. -/
private theorem ideal_coeff (hK : K.PosDef) (j : Fin r) (i : ℕ) (x : Vec r) :
    coeff hK ((1 - ideal K p i * K) *ᵥ x) j =
    (1-rate p * hK.isHermitian.eigenvalues j)^(2^i) * coeff hK x j := by
  induction i generalizing x with
  | zero =>
    have hlin (a b : Vec r) (t : ℝ) :
        coeff hK (a - t • b) j = coeff hK a j - t*coeff hK b j := by
      simp [coeff,mulVec_sub,mulVec_smul]
    rw [ideal,sub_mulVec,one_mulVec,←mulVec_mulVec,smul_mulVec,one_mulVec,
       hlin,coeff_apply,pow_zero,pow_one]
    ring
  | succ i ih =>
    have h : (1:Mat r)-ideal K p (i+1)*K =
        (1-ideal K p i*K)*(1-ideal K p i*K) := by
      rw [ideal]
      dsimp only
      noncomm_ring
    rw [h, ← mulVec_mulVec, ih, ih, pow_succ (2:ℕ), pow_mul]
    ring

private theorem scalar_decay {t : ℝ} (hl : (bound (5*p))⁻¹ ≤ t) (hu : t ≤ 1) :
    |(1-t)^(2^(8*p))| ≤ (bound (3*p))⁻¹ := by
  have ht : 0 < t := (inv_pos.mpr (bound_pos _)).trans_le hl
  have hprod : bound (3*p) ≤ (1+t)^(2^(8*p)) := by
    refine le_trans ?_ (one_add_mul_le_pow (a:=t) (by linarith) _)
    push_cast
    have hw : (2:ℝ)^(8*p)*(bound (5*p))⁻¹ = bound (3*p) := by
      change bound (8*p) * _ = _
      rw [show 8*p=3*p+5*p by omega,bound_add,mul_inv_cancel_right₀ (bound_pos _).ne']
    linarith only [hw, mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (2:ℝ)^(8*p))]
  have h : ((1-t)*(1+t))^(2^(8*p)) ≤ 1 :=
    pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hu) (by linarith)) (by nlinarith [sq_nonneg t])
  rw [mul_pow] at h
  rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hu) _), ← one_div, le_div_iff₀ (bound_pos _)]
  exact (mul_le_mul_of_nonneg_left hprod (pow_nonneg (sub_nonneg.mpr hu) _)).trans h

private theorem residual_norm (hK : K.PosDef) {i : ℕ} {t : ℝ}
    (hs : ∀ j, |(1-rate p * hK.isHermitian.eigenvalues j)^(2^i)| ≤ t) (x : Vec r) :
    len2 ((1 - ideal K p i*K)*ᵥ x) ≤ t^2 * len2 x := by
  rw [← coeff_len hK, ← coeff_len hK x, Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [ideal_coeff hK, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hs j) 2) (sq_nonneg _)

private theorem inverse_column (hK : K.PosDef)
    (hl : ∀ x, (bound p)⁻¹ * len2 x ≤ x ⬝ᵥ (K *ᵥ x)) (b : Fin r) :
    len2 (K⁻¹ *ᵥ Pi.single b 1) ≤ (bound p)^2 := by
  let x := K⁻¹ *ᵥ Pi.single b 1
  have he : K *ᵥ x = Pi.single b 1 := by
    unfold x
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hK.isUnit),one_mulVec]
  have hx : (bound p)⁻¹ * len2 x ≤ x b := by
    simpa only [he,dotProduct_single,mul_one] using hl x
  have hx' := (inv_mul_le_iff₀ (bound_pos p)).mp hx
  have hb : x b ≤ bound p := by
    by_contra! ht
    have hh := mul_lt_mul_of_pos_right ht ((bound_pos p).trans ht)
    nlinarith only [hh,hx',sq_entry x b]
  exact hx'.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hb (bound_pos _).le)

private theorem residual_entry (hK : K.PosDef)
    (hl : ∀ x, (bound p)⁻¹ * len2 x ≤ x ⬝ᵥ (K *ᵥ x)) {i : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hs : ∀ j, |(1-rate p * hK.isHermitian.eigenvalues j)^(2^i)| ≤ t) (a b : Fin r) :
    |ideal K p i a b - K⁻¹ a b| ≤ t * bound p := by
  let x := K⁻¹ *ᵥ Pi.single b 1
  have he : K *ᵥ x = Pi.single b 1 := by
    unfold x
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hK.isUnit),one_mulVec]
  have ht' : |((1 - ideal K p i*K)*ᵥ x) a| ≤ t*bound p := by
    apply le_of_sq_le_sq _ (mul_nonneg ht (bound_pos _).le)
    rw [sq_abs,mul_pow]
    exact (sq_entry _ _).trans ((residual_norm hK hs x).trans
      (mul_le_mul_of_nonneg_left (inverse_column hK hl b) (sq_nonneg _)))
  rw [sub_mulVec,one_mulVec,←mulVec_mulVec,he, Pi.sub_apply, abs_sub_comm,
    mulVec_single_one,show x = K⁻¹ *ᵥ Pi.single b 1 from rfl,mulVec_single_one] at ht'
  exact ht'

/-- Uniform size of all exact iterates, and the final entrywise error.
The lower bound on the quadratic form is supplied by the regularizer. -/
theorem ideal_spec (hp : 10 ≤ p) (hr : r ≤ 2^p) (hK : K.PosDef) (hb : Radix.Entry K p)
    (hl : ∀ x, (Radix.bound p)⁻¹ * len2 x ≤ x ⬝ᵥ (K *ᵥ x)) :
    (∀ i, Radix.Entry (ideal K p i) (2*p)) ∧
      ∀ a b, |ideal K p (8*p) a b - K⁻¹ a b| ≤ (Radix.bound (2*p))⁻¹ := by
  have spec := scaled_spectrum hr hK hb hl
  constructor
  · intro i a b
    have hs (j : Fin r) : |(1-rate p * hK.isHermitian.eigenvalues j)^(2^i)| ≤ 1 := by
      obtain ⟨hl',hu⟩ := spec j
      have ht := (inv_pos.mpr (bound_pos _)).trans_le hl'
      rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hu) _)]
      exact pow_le_one₀ (sub_nonneg.mpr hu) (by linarith)
    have h₁ := residual_entry hK hl zero_le_one hs a b
    have h₂ : |K⁻¹ a b| ≤ bound p := by
      have h := (sq_entry _ a).trans (inverse_column hK hl b)
      rw [mulVec_single_one] at h
      apply le_of_sq_le_sq _ (bound_pos p).le
      rw [sq_abs]
      exact h
    calc
      _ = |ideal K p i a b - K⁻¹ a b + K⁻¹ a b| := by rw [sub_add_cancel]
      _ ≤ 1 * bound p + bound p := (abs_add_le _ _).trans (add_le_add h₁ h₂)
      _ = bound (1+p) := by rw [bound_add, show bound 1 = 2 by norm_num [bound]]; ring
      _ ≤ bound (2*p) := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
  · intro a b
    have h := residual_entry (i := 8*p) hK hl (inv_pos.mpr (bound_pos (3*p))).le
      (fun j => scalar_decay (spec j).1 (spec j).2) a b
    rw [show 3*p=2*p+p by omega,bound_add,mul_inv, mul_assoc,
      inv_mul_cancel₀ (bound_pos _).ne',mul_one] at h
    exact h

#print axioms ideal_spec
end KE01.Quadratic

