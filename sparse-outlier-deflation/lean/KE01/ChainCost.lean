import KE01.Base

noncomputable section
open Finset
namespace KE01.ChainCost

/-- The fixed slack in the exponent needed for a chosen loss η at the endpoint. -/
def delta (η : ℝ) : ℝ := 9 * η / (8 + 6 * η)

theorem delta_pos {η : ℝ} (hη : 0 < η) : 0 < delta η := by
  unfold delta
  positivity

/-- The cost of the dense applications, after unrolling the recursion and
absorbing its overhead. Only this numerical expression is modeled here. -/
def endpoint (n N k κ δ : ℝ) : ℝ :=
  κ * k ^ 2 * (min (n/k) (Real.sqrt (N/k))) ^ (1/2 + δ)

theorem endpoint_bound {n N k κ η : ℝ} (hn : 0 ≤ n) (hN : 0 ≤ N)
    (hk : 0 < k) (hκ : 0 ≤ κ) (hη : 0 < η) :
    endpoint n N k κ (delta η) ≤ κ * (N + k ^ ((7:ℝ)/3 + η)) := by
  let t : ℝ := (1 + 3 * η)/(4 + 3 * η)
  let a : ℝ := 7/3 + η
  have ht : 0 < t := by unfold t; positivity
  have h1 : t < 1 := by
    unfold t
    rw [div_lt_iff₀ (by positivity : 0 < 4 + 3 * η)]
    linarith
  have hpow : 1/2 * (1/2 + delta η) = t := by
    unfold t delta
    have h : 0 < 8 + 6 * η := by positivity
    have h' : 0 < 4 + 3 * η := by positivity
    field_simp
    ring
  have ha : a * (1-t) = 2 - t := by
    unfold a t
    have h' : 0 < 4 + 3 * η := by positivity
    field_simp
    ring
  have hbase : (min (n/k) (Real.sqrt (N/k))) ^ (1/2 + delta η) ≤ (N/k)^t := by
    have hd := delta_pos hη
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ min (n/k) (Real.sqrt (N/k)))
      (min_le_right _ _) (by positivity : 0 ≤ 1/2 + delta η)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ N/k), hpow] at h
    rw [Real.sqrt_eq_rpow]
    exact h
  have harg : k^2 * (N/k)^t = N^t * (k^a)^(1-t) := by
    rw [← Real.rpow_mul hk.le, ha, Real.rpow_sub hk, Real.rpow_two, Real.div_rpow hN hk.le]
    ring
  have hmean := Real.geom_mean_le_arith_mean2_weighted ht.le (sub_nonneg.mpr h1.le)
    hN (Real.rpow_nonneg hk.le a) (by ring)
  unfold endpoint
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  refine (mul_le_mul_of_nonneg_left hbase (sq_nonneg k)).trans ?_
  rw [harg]
  refine hmean.trans (add_le_add ?_ ?_)
  · exact mul_le_of_le_one_left hN h1.le
  · exact mul_le_of_le_one_left (Real.rpow_nonneg hk.le a) (by linarith)

theorem endpoint_absorbed {n N k κ η ω : ℝ} (hn : 0 ≤ n) (hN : 0 ≤ N)
    (hk : 0 < k) (hκ : 0 ≤ κ) (hη : 0 < η) (hreg : κ ≤ k ^ (ω - 7/3 - η)) :
    endpoint n N k κ (delta η) ≤ N * κ + k ^ ω := by
  refine (endpoint_bound hn hN hk hκ hη).trans ?_
  rw [mul_add, mul_comm κ N]
  refine add_le_add le_rfl ?_
  calc κ * k ^ ((7:ℝ)/3+η)
      ≤ k ^ (ω - 7/3 - η) * k ^ ((7:ℝ)/3+η) :=
        mul_le_mul_of_nonneg_right hreg (by positivity)
    _ = k ^ ω := by rw [← Real.rpow_add hk]; congr 1; ring

/-- The loss from all recursion stages can be traded for any fixed positive
power of R. The schedule stops at the first T with B^(T²) ≥ R. -/
theorem absorb_depth {B R δ T : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ)
    (hR : B ^ ((T-1)^2) ≤ R) :
    B ^ (5*T + 7) ≤ R^δ * B ^ ((12:ℝ) + 25/(4*δ)) := by
  have hp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have he : 5*T + 7 ≤ (T-1)^2*δ + (12 + 25/(4*δ)) := by
    field_simp
    nlinarith [sq_nonneg (2 * δ * (T-1) - 5)]
  refine (Real.rpow_le_rpow_of_exponent_le hB he).trans ?_
  rw [Real.rpow_add hp, Real.rpow_mul hp.le]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hR hδ.le) (by positivity)

/-- Simultaneous bound for the sparsity and dense terms at one level. -/
theorem level {B R i T N k : ℝ} (hB : 1 ≤ B) (hR : 1 ≤ R)
    (hi : i ≤ T) (hN : 0 ≤ N) :
    B ^ (i + 1) * Real.sqrt (min (B ^ ((i+1)^2)) R) *
      (B ^ (4*i + 6) * (N / B ^ (i^2) + k^2))
    ≤ B^26 * N + Real.sqrt R * B ^ (5*T + 7) * k^2 := by
  have hp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let y := Real.sqrt (min (B ^ ((i+1)^2)) R)
  have hy : y ≤ B ^ (((i+1)^2)*(1/2:ℝ)) := by
    rw [Real.rpow_mul hp.le, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (min_le_left _ _)
  have hy' : y ≤ Real.sqrt R := Real.sqrt_le_sqrt (min_le_right _ _)
  have h1 : B ^ (i+1) * y * B ^ (4*i+6) / B ^ (i^2) ≤ B^26 := by
    calc
      _ ≤ B^(i+1) * B ^ (((i+1)^2)*(1/2:ℝ)) * B^(4*i+6) / B^(i^2) := by
        gcongr
      _ ≤ B^26 := by
        rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_sub hp,
          ← Real.rpow_natCast B 26]
        apply Real.rpow_le_rpow_of_exponent_le hB
        norm_num
        nlinarith [sq_nonneg (i-6)]
  have h2 : B ^ (i+1) * y * B ^ (4*i+6) ≤ Real.sqrt R * B ^ (5*T+7) := by
    rw [mul_comm _ y, mul_assoc, ← Real.rpow_add hp]
    exact mul_le_mul hy' (Real.rpow_le_rpow_of_exponent_le hB (by linarith)) (by positivity)
      (by positivity)
  calc
    _ = B ^ (i+1) * y * B ^ (4*i+6) / B ^ (i^2) * N +
          B ^ (i+1) * y * B ^ (4*i+6) * k^2 := by unfold y; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h1 hN)
      (mul_le_mul_of_nonneg_right h2 (sq_nonneg k))

def rho (B R : ℝ) (i : ℕ) := min (B ^ ((i:ℝ)^2)) R

def pref (B R : ℝ) (i : ℕ) := B ^ (i:ℝ) * Real.sqrt (rho B R i)

private theorem pref_nonneg {B R : ℝ} (hB : 1 ≤ B) (i : ℕ) : 0 ≤ pref B R i := by
  have hp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  unfold pref
  positivity

/-- The edge recurrence telescopes after multiplying by prefix weights. -/
private theorem telescope {B R : ℝ} {T : ℕ} {w t : ℕ → ℝ}
    (hB : 1 ≤ B) (hR : 1 ≤ R)
    (hedge : ∀ i < T, t i ≤ B * Real.sqrt (rho B R (i+1) / rho B R i) *
                               (w i + t (i+1))) :
    t 0 ≤ (∑ i ∈ range T, pref B R (i+1) * w i) + pref B R T * t T := by
  have hp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one hR
  induction T with
  | zero =>
    simp [pref, rho, min_eq_left hR]
  | succ T ih =>
    specialize ih (fun i hi => hedge i (by omega))
    have hstep := mul_le_mul_of_nonneg_left (hedge T (by omega)) (pref_nonneg (R := R) hB T)
    have hval : pref B R T * (B * Real.sqrt (rho B R (T+1) / rho B R T)) =
        pref B R (T+1) := by
      have hpos (i : ℕ) : 0 < rho B R i := by unfold rho; positivity
      have hn := Real.sqrt_pos.mpr (hpos T)
      unfold pref
      rw [Real.sqrt_div (hpos (T+1)).le, Nat.cast_add, Nat.cast_one, Real.rpow_add hp,
        Real.rpow_one]
      field_simp
    rw [← mul_assoc, hval, mul_add] at hstep
    rw [sum_range_succ, add_assoc]
    exact ih.trans (add_le_add le_rfl hstep)

/-- A conditional bound for a numerical recurrence. The hypotheses expose
every size and per-edge inequality. This does not construct a solver. -/
theorem unroll {B R N k A : ℝ} {T : ℕ} {w t : ℕ → ℝ}
    (hB : 1 ≤ B) (hR : 1 ≤ R) (hN : 0 ≤ N) (hA : 0 ≤ A)
    (hedge : ∀ i < T, t i ≤ B * Real.sqrt (rho B R (i+1) / rho B R i) *
                               (w i + t (i+1)))
    (hcap : ∀ i < T, w i ≤ A * (B ^ (4*(i:ℝ)+6) * (N / B ^ ((i:ℝ)^2) + k^2)))
    (hlast : t T ≤ A * k^2) :
    t 0 ≤ (T+1:ℝ) * A * (B^26 * N + Real.sqrt R * B ^ (5*(T:ℝ)+7) * k^2) := by
  have hp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let u := B^26 * N + Real.sqrt R * B ^ (5*(T:ℝ)+7) * k^2
  have hi : ∀ i ∈ range T, pref B R (i+1) * w i ≤ A * u := by
    intro i h
    have hlt := mem_range.mp h
    refine (mul_le_mul_of_nonneg_left (hcap i hlt) (pref_nonneg (R := R) hB (i+1))).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hA
    unfold pref rho u
    rw [Nat.cast_add, Nat.cast_one]
    exact level hB hR (by exact_mod_cast hlt.le) hN
  have hj : pref B R T * t T ≤ A * u := by
    refine (mul_le_mul_of_nonneg_left hlast (pref_nonneg (R := R) hB T)).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hA
    refine le_add_of_nonneg_of_le (by positivity) ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg k)
    unfold pref rho
    rw [mul_comm]
    exact mul_le_mul (Real.sqrt_le_sqrt (min_le_right _ _))
      (Real.rpow_le_rpow_of_exponent_le hB (by linarith [(Nat.cast_nonneg (α := ℝ) T)]))
      (by positivity) (by positivity)
  refine (telescope hB hR hedge).trans ?_
  refine (add_le_add (sum_le_sum hi) hj).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  change (T:ℝ) * (A * u) + A * u ≤ (T+1:ℝ) * A * u
  exact le_of_eq (by ring)

theorem rounded_endpoint {n N k κ η B R T ω : ℝ}
    (hn : 0 ≤ n) (hN : 0 ≤ N) (hk : 0 < k) (hκ : 0 ≤ κ) (hη : 0 < η)
    (hreg : κ ≤ k ^ (ω - 7/3 - η)) (hB : 1 ≤ B)
    (hR : B ^ ((T-1)^2) ≤ R) (hmin : R ≤ 4 * min (n/k) (Real.sqrt (N/k))) :
    κ * (Real.sqrt R * B ^ (5*T+7) * k^2) ≤
       (4:ℝ) ^ ((1:ℝ)/2 + delta η) * B ^ ((12:ℝ)+25/(4*delta η)) * (N*κ + k^ω) := by
  have hp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hd := delta_pos hη
  let b := B ^ ((12:ℝ)+25/(4*delta η))
  let α := (1:ℝ)/2 + delta η
  let m := min (n/k) (Real.sqrt (N/k))
  have hm : 0 ≤ m := by unfold m; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  calc
    _ ≤ κ * (Real.sqrt R * (R ^ delta η * b) * k^2) := by
      gcongr
      exact absorb_depth hB hd hR
    _ = b * (κ * k^2) * R^α := by
      unfold α
      rw [Real.rpow_add hr, Real.sqrt_eq_rpow]; ring
    _ ≤ b * (κ * k^2) * (4 * m)^α := by
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hmin ?_) (by positivity)
      unfold α; positivity
    _ = (4:ℝ)^α * b * endpoint n N k κ (delta η) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hm]
      change b * (κ * k^2) * (4 ^ α * m ^ α) = 4 ^ α * b * (κ * k^2 * m ^ α)
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (endpoint_absorbed hn hN hk hκ hη hreg) (by positivity)

/-- Cost of κ repetitions of a suffix recurrence under the displayed
parameters. This is arithmetic about the recurrence, independent of how
the matrices or random choices are obtained. The factor A collects
polynomial logarithmic overheads in the size caps. -/
theorem chain_regime {B R n N k A κ η ω : ℝ} {T : ℕ} {w t : ℕ → ℝ}
    (hn : 0 ≤ n) (hN : 0 ≤ N) (hk : 0 < k) (hκ : 0 ≤ κ) (hη : 0 < η)
    (hreg : κ ≤ k ^ (ω - 7/3 - η))
    (hB : 1 ≤ B) (hR : 1 ≤ R) (hA : 0 ≤ A)
    (hdepth : B ^ (((T:ℝ)-1)^2) ≤ R) (hmin : R ≤ 4 * min (n/k) (Real.sqrt (N/k)))
    (hedge : ∀ i < T, t i ≤ B * Real.sqrt (rho B R (i+1) / rho B R i) *
                               (w i + t (i+1)))
    (hcap : ∀ i < T, w i ≤ A * (B ^ (4*(i:ℝ)+6) * (N / B ^ ((i:ℝ)^2) + k^2)))
    (hlast : t T ≤ A * k^2) :
    κ * t 0 ≤ (T+1:ℝ) * A *
      (B^26 + (4:ℝ)^((1:ℝ)/2+delta η) * B^((12:ℝ)+25/(4*delta η))) *
        (N*κ + k^ω) := by
  have hp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have htotal := unroll hB hR hN hA hedge hcap hlast
  have hdense := rounded_endpoint hn hN hk hκ hη hreg hB hdepth hmin
  have hsparse : κ * (B^26 * N) ≤ B^26 * (N*κ + k^ω) := by
    rw [mul_left_comm, mul_comm κ N]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine (mul_le_mul_of_nonneg_left htotal hκ).trans ?_
  rw [mul_left_comm κ, mul_assoc ((T+1:ℝ)*A)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add, add_mul]
  exact add_le_add hsparse hdense

end KE01.ChainCost
