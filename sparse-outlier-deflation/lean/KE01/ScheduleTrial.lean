import KE01.ScheduleBound
import KE01.Power
import KE01.Endpoint

/-! Consequences of the normalized input and Rayleigh-certified trial
history for the actual shifts and the numerical recurrence. -/

noncomputable section
open KE01.Power
namespace KE01.Schedule

variable {B R L T n N k C s i j : ℕ} {t w : ℕ → ℕ} {κ η ω ε : ℝ} {A : Mat n}

def shift (n j B R i : ℕ) (κ : ℝ) : ℝ :=
  16 * κ^2 * scale n j * rhoN B R i

theorem shift_floor (hn : 0 < n) (hκ : 1 ≤ κ) (hB : 1 ≤ B) (hR : 1 ≤ R) :
    scale n j ≤ shift n j B R i κ := by
  have hr : 1 ≤ (rhoN B R i:ℝ) := by exact_mod_cast (show 1 ≤ rhoN B R i from rhoN_pos hB hR i)
  have hh : (1:ℝ) ≤ 16 * κ^2 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hκ)
  unfold shift
  have hs := scale_pos hn j
  exact (le_mul_of_one_le_left hs.le hh).trans (le_mul_of_one_le_right (by positivity) hr)

theorem shift_ratio (hn : 0 < n) (hκ : 1 ≤ κ) (B R i j : ℕ) :
    shift n j B R (i+1) κ / shift n j B R i κ =
      (rhoN B R (i+1):ℝ) / rhoN B R i := by
  have hs := scale_pos hn j
  have hk : 0 < κ := by linarith
  unfold shift
  exact mul_div_mul_left _ _ (by positivity)

theorem shift_mono (hn : 0 < n) (hB : 1 ≤ B) :
    Monotone (fun i => shift n j B R i κ) := by
  intro a b hab
  have hs := scale_pos hn j
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (rhoN_mono hB R hab)) (by positivity)

/-- The root for a ridge probe uses only dyadic powers and field operations. -/
theorem shift_root (hκ : 1 ≤ κ) (hB : B = base C L) (hR : R = rounded n N k) :
    ∃ a : ℕ, Real.sqrt (shift n j B R i κ) =
      4*κ*(n:ℝ)/2^j * 2^a := by
  subst B R
  obtain ⟨a,ha⟩ := rhoN_power (C:=C) (L:=L) (n:=n) (N:=N) (k:=k) i
  refine ⟨a, ?_⟩
  have hκ' : 0 < κ := by linarith
  have squaring (m : ℕ) : ((2:ℝ)^m)^2 = 4^m := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hs : shift n j (base C L) (rounded n N k) i κ = (4*κ*(n:ℝ)/2^j * 2^a)^2 := by
    rw [shift, ha, Nat.cast_pow, Nat.cast_ofNat, scale, mul_pow, div_pow,
      squaring j, squaring a]
    ring
  rw [hs, Real.sqrt_sq (by positivity)]

theorem shift_ratio_root (hn : 0 < n) (hκ : 1 ≤ κ)
    (hB : B = base C L) (hR : R = rounded n N k) :
    ∃ a : ℕ, Real.sqrt (shift n j B R (i+1) κ / shift n j B R i κ) = (2:ℝ)^a := by
  subst B R
  obtain ⟨⟨a,ha⟩,hb⟩ := ratioN_spec (n:=n) (N:=N) (k:=k) (C:=C) (L:=L) i
  refine ⟨a, ?_⟩
  rw [shift_ratio hn hκ, rhoN_cast, rhoN_cast, ← hb, ha, Nat.cast_pow, Nat.cast_ofNat,
      show (4:ℝ)^a = ((2:ℝ)^a)^2 by
        rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]

/-- The terminal ascent can use at most j factors of four. -/
theorem ascent_exists (hu : scale n j ≤ u) :
    ∃ p : ℕ, (n:ℝ)^2 ≤ 4^p * u :=
  ⟨j, by rw [scale, div_le_iff₀ (by positivity), mul_comm u] at hu; exact hu⟩

open scoped Classical in
def ascent (n j : ℕ) (u : ℝ) : ℕ :=
  if h : scale n j ≤ u then Nat.find (ascent_exists h) else 0

theorem ascent_spec (hu : scale n j ≤ u) :
    ascent n j u ≤ j ∧ (n:ℝ)^2 ≤ 4^(ascent n j u) * u ∧
      ∀ l < ascent n j u, 4^l*u < (n:ℝ)^2 := by
  rw [ascent, dite_eq_left hu]
  have h := hu
  rw [scale, div_le_iff₀ (by positivity), mul_comm u] at h
  exact ⟨Nat.find_min' (ascent_exists hu) h, Nat.find_spec (ascent_exists hu),
    fun _ hl => lt_of_not_ge (Nat.find_min (ascent_exists hu) hl)⟩

theorem rounded_size (hk : 1 ≤ k) :
    n ≤ k * rounded n N k ∨ N ≤ k * (rounded n N k)^2 := by
  rw [mul_comm k, mul_comm k]
  exact rounded_covers hk

/-- The computed terminal shift meets the mask and score-mass assumptions
at the bottom of the terminal descent, hence also above it. -/
theorem terminal_estimates (hk : 1 ≤ k) (hkn : k < n) (hA : IsUnit A.det)
    (h : Normalized A) (hκ : 1 ≤ κ) (htail : sv A k ≤ κ * sv A (n-1))
    (hj : Reached A j) (hB : 1 < B) (hR : R = rounded n (nnz A) k)
    {u : ℝ} (hu : shift n j B R (depth B R) κ ≤ u) :
    let M := endpoint A R k
    (∀ x, Stack.ridge A u x ≤ 5 * Stack.ridge M u x ∧
      Stack.ridge M u x ≤ 5 * Stack.ridge A u x) ∧
    (∑ i, Stack.score M u i) ≤ 5*k := by
  have hn : 0 < n := by omega
  have hr : 1 < R := by rw [hR]; exact rounded_gt_one hk hkn (Cubic.dim_le_nnz hA)
  have hs := (scale_pos hn j).trans_le ((shift_floor hn hκ hB.le hr.le).trans hu)
  apply endpoint_bound (by omega) (by rw [hR]; exact rounded_size hk) hs
  refine le_trans ?_ hu
  rw [shift, rhoN_last hB, mul_comm _ (R:ℝ)]
  exact mul_le_mul_of_nonneg_left (trial_bounds hkn hA h htail hj).2.1 (by positivity)

def logScale (A : Mat n) (ε : ℝ) :=
  1 + Real.log ((n:ℝ) * (sv A 0 / sv A (n-1)) / ε)

/-- A single input-dependent logarithm controls the budget on every reached trial. -/
theorem budget_log (hkn : k < n) (hA : IsUnit A.det) (h : Normalized A)
    (htail : sv A k ≤ κ * sv A (n-1)) (hj : Reached A j) (he : 0 < ε) (he' : ε < 1/2) :
    (budget n j ε : ℝ) ≤ 13 * logScale A ε := by
  have hn : 0 < n := by omega
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  let c := sv A 0 / sv A (n-1)
  have hc : 1 ≤ c := (one_le_div (sv_pos hn hA)).mpr (sv_mono A (Nat.zero_le _))
  have hc' : 0 < c := by linarith
  let x := (n:ℝ)*c/ε
  have hnx : (n:ℝ)*c ≤ x := (le_div_iff₀ he).mpr
    (mul_le_of_le_one_right (by positivity) (by linarith))
  have hne : (n:ℝ)/ε ≤ x := div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) hc) he.le
  have hx := (one_le_mul_of_one_le_of_one_le hn' hc).trans hnx
  have hx' : 0 < x := by linarith
  have hlog := Real.log_nonneg hx
  have hlog4 : (1:ℝ)/2 ≤ Real.log 4 :=
    (by norm_num : (1:ℝ)/2 ≤ 1 - 4⁻¹).trans (Real.one_sub_inv_le_log_of_pos (by norm_num))
  have hnum : 16*(n:ℝ)^2*c^2 ≤ 4^2*x^2 := by
    rw [mul_assoc, ← mul_pow, show (16:ℝ) = 4^2 by norm_num]
    gcongr
  have hj' : (j:ℝ) ≤ 2 + 4 * Real.log x := by
    refine (trial_bounds hkn hA h htail hj).2.2.trans ?_
    rw [div_le_iff₀ (by linarith : 0 < Real.log 4)]
    refine (Real.log_le_log (by positivity) hnum).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  have hh := (budget_spec hn j he he').2.2.2
  change (budget n j ε : ℝ) ≤ 13*(1+Real.log x)
  linarith only [hh, hj', hlog, Real.log_le_log (by positivity) hne]


/-- Bounds all suffixes at a reached trial, with the actual trial budget.
This is conditional on the integer caps and the per-level operation costs. -/
theorem trial_regime (hk : 1 ≤ k) (hkn : k < n) (hA : IsUnit A.det)
    (h : Normalized A) (hκ : 1 ≤ κ) (htail : sv A k ≤ κ * sv A (n-1))
    (he : 0 < ε) (he' : ε < 1/2) (hC : 2 ≤ C) (hη : 0 < η)
    (hreg : κ ≤ (k:ℝ) ^ (ω - 7/3 - η)) (hj : Reached A j) :
    let L := budget n j ε
    let B := base C L
    let R := rounded n (nnz A) k
    let T := depth B R
    Caps B R T L (nnz A) k w → Edges B R T w t → ∀ s ≤ T,
    κ * ((t s:ℝ) + w s) ≤ coefficient C (ChainCost.delta η) *
      (13 * logScale A ε)^(logPower (ChainCost.delta η)) *
        ((nnz A:ℝ)*κ + (k:ℝ)^ω) := by
  intro L B R T hc hedge s hs
  obtain ⟨hL, hd, _⟩ := budget_spec (by omega : 0 < n) j he he'
  have hκ' : 0 ≤ κ := by linarith
  have hb := budget_log hkn hA h htail hj he he'
  refine (scheduled_regime hk hkn (Cubic.dim_le_nnz hA) hC hL hd hκ' hη hreg
    rfl rfl rfl hc hedge hs).trans ?_
  have hcoef := coefficient_nonneg C (ChainCost.delta η)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hb _) hcoef) (by positivity)

/-- Normalize an arbitrary nonsingular input using one of its entries.
The operation bound uses its original support cardinality and condition
number. No bound on a spectral gap enters the recurrence estimate. -/
theorem input_regime (hk : 1 ≤ k) (hkn : k < n) (hA : IsUnit A.det)
    (hκ : 1 ≤ κ) (htail : sv A k ≤ κ * sv A (n-1))
    (he : 0 < ε) (he' : ε < 1/2) (hC : 2 ≤ C) (hη : 0 < η)
    (hreg : κ ≤ (k:ℝ) ^ (ω - 7/3 - η)) :
    ∃ a b, let c := |A a b|⁻¹
           0 < c ∧ Normalized (c • A) ∧ nnz (c • A) = nnz A ∧
           ∀ j, Reached (c • A) j →
             let L := budget n j ε
             let B := base C L
             let R := rounded n (nnz A) k
             let T := depth B R
             ∀ w t, Caps B R T L (nnz A) k w → Edges B R T w t → ∀ s ≤ T,
             κ * ((t s:ℝ) + w s) ≤ coefficient C (ChainCost.delta η) *
               (13 * logScale A ε)^(logPower (ChainCost.delta η)) *
                 ((nnz A:ℝ)*κ + (k:ℝ)^ω) := by
  obtain ⟨a,b,hc,hn,hdet,hsize,hsv,hcond⟩ := normalize hkn hA htail
  refine ⟨a,b,hc,hn,hsize,?_⟩
  intro j hj L B R T w t
  have htrial := trial_regime (w:=w) (t:=t) hk hkn hdet hn hκ hsv he he' hC hη hreg hj
  unfold logScale at htrial
  rw [hsize, hcond] at htrial
  exact htrial

end KE01.Schedule
