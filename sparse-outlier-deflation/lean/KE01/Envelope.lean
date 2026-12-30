import KE01.ScheduleTotal

/-! Uniform upper bounds for the sum of the per-phase charges.
The power of X and coefficient depend only on the fixed exponent slack. -/

noncomputable section
namespace KE01.Schedule

def phase (B L k : ℕ) (η Y : ℝ) :=
  10^13 * (L:ℝ)^3 * (B:ℝ)^3 *
    ((coefficient 2000000 (ChainCost.delta η) + 1) *
      (L:ℝ)^logPower (ChainCost.delta η) * Y) +
    15 * ((capScale L:ℝ) * k)^3

def ceilingCoefficient (η : ℝ) :=
  3 * 10^13 * (4 * (2000000:ℝ)^2)^3 *
    (coefficient 2000000 (ChainCost.delta η) + 1) + 45 * 10^90

def ceilingWork (X η Y : ℝ) (k : ℕ) :=
  ceilingCoefficient η * X^(logPower (ChainCost.delta η) + 10) * (Y + (k:ℝ)^3)

def globalWork (X η Y : ℝ) (k : ℕ) :=
  2 * ceilingCoefficient η * X^(logPower (ChainCost.delta η) + 11) * (Y + (k:ℝ)^3)

theorem ceilingWork_nonneg {k : ℕ} {η X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    0 ≤ ceilingWork X η Y k := by
  have := coefficient_nonneg 2000000 (ChainCost.delta η)
  unfold ceilingWork ceilingCoefficient
  positivity

/-- The base is quadratic in L. Its cube contributes six powers, the
remaining factors four. The separate cubic construction has power 31. -/
theorem phase_ceiling {B L k : ℕ} {η X Y : ℝ} (hB : B = base 2000000 L)
    (hl : 1 ≤ L) (hx : (L:ℝ) ≤ X) (hy : 0 ≤ Y) :
    (3:ℝ)*L * phase B L k η Y ≤ ceilingWork X η Y k := by
  let q := logPower (ChainCost.delta η)
  let c := coefficient 2000000 (ChainCost.delta η)
  let a := 3 * 10^13 * (4 * (2000000:ℝ)^2)^3 * (c + 1)
  have hc : 0 ≤ c := coefficient_nonneg _ _
  have ha : 0 ≤ a := by unfold a; positivity
  have h1 : 1 ≤ X := le_trans (by exact_mod_cast hl : 1 ≤ (L:ℝ)) hx
  have h0 : 0 ≤ X := zero_le_one.trans h1
  have hb : (B:ℝ) ≤ 4 * (2000000 * X)^2 := by
    rw [hB]
    refine le_trans (b := 4 * (2000000 * (L:ℝ))^2) ?_ (by gcongr)
    exact_mod_cast (base_spec (by decide : 2 ≤ 2000000) hl).2.2.le
  have hcap : (capScale L:ℝ) ≤ 10^30 * X^10 := by
    unfold capScale
    push_cast
    gcongr
    norm_num
  have hp : X^31 ≤ X^(q+10) := by
    apply pow_le_pow_right₀ h1
    unfold q logPower
    omega
  unfold phase
  calc
    _ ≤ 3*X * (10^13 * X^3 * (4*(2000000*X)^2)^3 * ((c+1)*X^q*Y) +
        15 * (10^30*X^10*k)^3) := by
      change 3*(L:ℝ)*(10^13*(L:ℝ)^3*(B:ℝ)^3*((c+1)*(L:ℝ)^q*Y) +
        15*((capScale L:ℝ)*k)^3) ≤ _
      gcongr
    _ = a*X^(q+10)*Y + 45*10^90*X^31*(k:ℝ)^3 := by
      unfold a
      rw [pow_add X q]
      ring
    _ ≤ a*X^(q+10)*(Y+(k:ℝ)^3) + 45*10^90*X^(q+10)*(Y+(k:ℝ)^3) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity))
          (le_add_of_nonneg_left hy) (by positivity) (by positivity))
    _ = ceilingWork X η Y k := by
      rw [← add_mul, ← add_mul]
      rfl

/-- At most ceil X trials, costing one additional logarithmic power. -/
theorem envelope_total {k : ℕ} {η X Y : ℝ} (hx : 1 ≤ X) (hy : 0 ≤ Y) :
    (⌈X⌉₊:ℝ) * ceilingWork X η Y k ≤ globalWork X η Y k := by
  have h0 : 0 ≤ X := zero_le_one.trans hx
  have h : (⌈X⌉₊:ℝ) ≤ 2 * X := (Nat.ceil_lt_add_one h0).le.trans (by linarith)
  refine le_trans (mul_le_mul_of_nonneg_right h (ceilingWork_nonneg h0 hy)) ?_
  unfold ceilingWork globalWork
  rw [show logPower (ChainCost.delta η)+11 = logPower (ChainCost.delta η)+10+1 by omega,
    pow_succ X (logPower (ChainCost.delta η)+10)]
  exact le_of_eq (by ring)

end KE01.Schedule
