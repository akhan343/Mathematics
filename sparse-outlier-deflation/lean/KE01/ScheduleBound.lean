import KE01.ScheduleCost

/-! Explicit polynomial losses for a chosen fixed exponent slack. -/

noncomputable section
namespace KE01.Schedule

variable {B R L T n N k C s : ℕ} {t w : ℕ → ℕ} {κ η ω δ : ℝ}

def degree (δ : ℝ) := max 26 ⌈(12:ℝ)+25/(4*δ)⌉₊

def logPower (δ : ℝ) : ℕ := 21 + 2*(degree δ + 1)

def coefficient (C : ℕ) (δ : ℝ) : ℝ :=
  20 * ((10:ℝ)^30)^2 * (1 + (4:ℝ)^((1:ℝ)/2+δ)) * (4*(C:ℝ)^2)^(degree δ + 1)

theorem coefficient_nonneg (C : ℕ) (δ : ℝ) : 0 ≤ coefficient C δ := by
  unfold coefficient
  positivity

private theorem factor_le {b : ℝ} (hb : 1 ≤ b) (δ : ℝ) :
    b^26 + (4:ℝ)^((1:ℝ)/2+δ) * b^((12:ℝ)+25/(4*δ)) ≤
    (1 + (4:ℝ)^((1:ℝ)/2+δ)) * b^(degree δ) := by
  rw [add_mul, one_mul]
  refine add_le_add (pow_le_pow_right₀ hb (le_max_left _ _)) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hb
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))

/-- Uniform overhead including the integer ceiling in the base and the
larger of the terminal and interior size charges. -/
theorem overhead (hC : 2 ≤ C) (hL : 1 ≤ L) (hT : T ≤ L)
    (hB : B = base C L) (δ : ℝ) :
    (T+1:ℝ) * allowance B L *
      ((B:ℝ)^26 + (4:ℝ)^((1:ℝ)/2+δ) * (B:ℝ)^((12:ℝ)+25/(4*δ))) ≤
    coefficient C δ * (L:ℝ)^(logPower δ) := by
  have h1 : 1 ≤ (B:ℝ) := by
    rw [hB]
    exact_mod_cast (show 1 ≤ base C L from le_trans (by decide) (base_spec hC hL).1)
  have hb : (B:ℝ) ≤ 4 * (C:ℝ)^2 * (L:ℝ)^2 := by
    rw [hB, mul_assoc, ← mul_pow]
    exact_mod_cast (base_spec hC hL).2.2.le
  have h2 : (L:ℝ) ≥ 1 := by exact_mod_cast hL
  have h3 : (T:ℝ) ≤ L := by exact_mod_cast hT
  have ha : (allowance B L:ℝ) = ((B:ℝ)+1)*5*((10:ℝ)^30 * (L:ℝ)^10)^2 := by
    unfold allowance capScale
    norm_num
  rw [ha]
  calc
    _ ≤ (2*(L:ℝ)) * ((2*(B:ℝ))*5*((10:ℝ)^30 * (L:ℝ)^10)^2) *
         ((1 + (4:ℝ)^((1:ℝ)/2+δ)) * (B:ℝ)^(degree δ)) := by
      refine mul_le_mul ?_ (factor_le h1 δ) (by positivity) (by positivity)
      gcongr <;> linarith
    _ = 20 * ((10:ℝ)^30)^2 * (1 + (4:ℝ)^((1:ℝ)/2+δ)) *
          (B:ℝ)^(degree δ + 1) * (L:ℝ)^21 := by rw [pow_succ]; ring
    _ ≤ 20 * ((10:ℝ)^30)^2 * (1 + (4:ℝ)^((1:ℝ)/2+δ)) *
          (4 * (C:ℝ)^2 * (L:ℝ)^2)^(degree δ + 1) * (L:ℝ)^21 := by gcongr
    _ = _ := by
      unfold coefficient logPower
      rw [mul_pow (4*(C:ℝ)^2) ((L:ℝ)^2), pow_add (L:ℝ) 21, pow_mul (L:ℝ) 2]
      ring

/-- Every suffix of the concrete schedule, with no free depth, rounding
error or assumed polylogarithmic factor. The remaining hypotheses are
exactly the integer size tests and the local application-cost inequalities. -/
theorem scheduled_regime (hk : 1 ≤ k) (hkn : k < n) (hn : n ≤ N)
    (hC : 2 ≤ C) (hL : 1 ≤ L) (hdim : n ≤ 2^L)
    (hκ : 0 ≤ κ) (hη : 0 < η) (hreg : κ ≤ (k:ℝ) ^ (ω - 7/3 - η))
    (hB : B = base C L) (hR : R = rounded n N k) (hT : T = depth B R)
    (hc : Caps B R T L N k w) (he : Edges B R T w t) (hs : s ≤ T) :
    κ * ((t s:ℝ) + w s) ≤ coefficient C (ChainCost.delta η) *
      (L:ℝ)^(logPower (ChainCost.delta η)) * ((N:ℝ)*κ + (k:ℝ)^ω) := by
  have h4 : 4 ≤ B := by rw [hB]; exact (base_spec hC hL).1
  have htl : T ≤ L := by
    rw [hT, hR]
    exact depth_le h4 (rounded_le hk hdim)
  refine (suffix_regime hk hkn hn hL hκ hη hreg (by omega) hR hT hc he hs).trans ?_
  exact mul_le_mul_of_nonneg_right (overhead hC hL htl hB _) (by positivity)

/-- The same numerical conclusion without any restriction on κ in terms of k. -/
theorem scheduled_uniform (hk : 1 ≤ k) (hkn : k < n) (hn : n ≤ N)
    (hC : 2 ≤ C) (hL : 1 ≤ L) (hdim : n ≤ 2^L) (hκ : 0 ≤ κ) (hη : 0 < η)
    (hB : B = base C L) (hR : R = rounded n N k) (hT : T = depth B R)
    (hc : Caps B R T L N k w) (he : Edges B R T w t) (hs : s ≤ T) :
    κ * ((t s:ℝ) + w s) ≤ coefficient C (ChainCost.delta η) *
      (L:ℝ)^(logPower (ChainCost.delta η)) * (κ * ((N:ℝ) + (k:ℝ)^(7/3+η))) := by
  have hreg : (1:ℝ) ≤ (k:ℝ) ^ (7/3 + η - 7/3 - η) := by
    rw [show (7:ℝ)/3 + η - 7/3 - η = 0 by ring, Real.rpow_zero]
  have h := scheduled_regime (ω:=7/3+η) hk hkn hn hC hL hdim zero_le_one hη hreg
    hB hR hT hc he hs
  rw [one_mul, mul_one] at h
  rw [mul_left_comm _ κ]
  exact mul_le_mul_of_nonneg_left h hκ

end KE01.Schedule
