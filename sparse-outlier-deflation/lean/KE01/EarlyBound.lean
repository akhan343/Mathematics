import KE01.Early

/-! # Uniform scalar envelope for a filtered terminal level

The terminal width contributes the shifted mass N/R + k². We charge it
k times for construction. Repeated applications are charged κ times
after unrolling the scalar recurrence. The two inequalities defining
the cutoff are used in opposite directions for these two bills.
-/

noncomputable section
namespace KE01.TracePower.Early.Params
variable {n : ℕ} (p : Params n)

/-- Costs are indexed from the top of the chain. The last index p.T
is the cost of applying the entire chain once. -/
def quota : ℕ → ℝ
  | 0 => 4*(10^70*(p.L:ℝ)^26)*(p.topCap+(p.k:ℝ)^2)
  | r+1 =>
    let i := p.T - (r+1)
    (p.B:ℝ) * Real.sqrt (p.γ i) * (p.cap i + quota r)

/-- A common monomial bound for filtered setup and for repeated
applications of every suffix. -/
def limit : ℝ := 10^2000 * (p.L:ℝ)^200 * ((nnz p.A:ℝ)*p.κ + (p.k:ℝ)^3)

private theorem realB : (1:ℝ) ≤ p.B := by exact_mod_cast p.Bgt.le
private theorem realR : (1:ℝ) ≤ p.R := by exact_mod_cast p.Rgt.le
private theorem realL : (1:ℝ) ≤ p.L := by exact_mod_cast p.hl
private theorem realκ : 0 ≤ p.κ := zero_le_one.trans p.d.bound

theorem quota_nonneg (r : ℕ) : 0 ≤ p.quota r := by
  induction r with
  | zero =>
    have h : 0 < p.topCap := insideCap_pos p.d.hk p.hL p.realB
      (lt_of_lt_of_le zero_lt_one p.realR)
    rw [quota]
    positivity
  | succ r ih =>
    have h : 0 < p.cap (p.T-(r+1)) := insideCap_pos p.d.hk p.hL p.realB (p.ρpos _)
    rw [quota]
    dsimp only
    positivity

theorem quota_mono : Monotone p.quota := by
  apply monotone_nat_of_le_succ
  intro r
  let i := p.T - (r+1)
  have h : 0 < p.cap i := insideCap_pos p.d.hk p.hL p.realB (p.ρpos _)
  have he : 1 ≤ (p.B:ℝ)*Real.sqrt (p.γ i) :=
    one_le_mul_of_one_le_of_one_le p.realB (Real.one_le_sqrt.mpr (p.ge_one _))
  rw [quota]
  exact (le_add_of_nonneg_left h.le).trans (le_mul_of_one_le_left
    (add_nonneg h.le (p.quota_nonneg r)) he)

theorem limit_nonneg : 0 ≤ p.limit := by
  have := p.realκ
  unfold limit
  positivity

private def mass := (nnz p.A:ℝ)/p.R + (p.k:ℝ)^2
private def factor := (10:ℝ)^102 * (p.L:ℝ)^36 * (p.B:ℝ)^6

private theorem mass_nn : 0 ≤ p.mass := by unfold mass; positivity
private theorem factor_nn : 0 ≤ p.factor := by unfold factor; positivity

private theorem cap_factor : 10^30 * (p.L:ℝ)^10 ≤ p.factor := by
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity :
    0 ≤ (10:ℝ)^102 * (p.L:ℝ)^36) (one_le_pow₀ p.realB (n := 6)))
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide : 30 ≤ 102))
    (pow_le_pow_right₀ p.realL (by decide : 10 ≤ 36)) (by positivity) (by positivity)

private theorem top_factor : p.quota 0 ≤ p.factor * p.mass := by
  have hk : (p.k:ℝ)^2 ≤ p.mass := le_add_of_nonneg_left (by positivity)
  have h1 : 1 ≤ 10^30 * (p.L:ℝ)^10 * (p.B:ℝ)^6 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ p.realL)) (one_le_pow₀ p.realB)
  have he : p.topCap = 10^30 * (p.L:ℝ)^10 * (p.B:ℝ)^6 * p.mass := rfl
  have hm : (p.k:ℝ)^2 ≤ p.topCap :=
    hk.trans ((le_mul_of_one_le_left p.mass_nn h1).trans_eq he.symm)
  rw [quota]
  calc
    _ ≤ 4 * (10^70 * (p.L:ℝ)^26) * (2 * p.topCap) :=
      mul_le_mul_of_nonneg_left (by linarith only [hm]) (by positivity)
    _ = (8 * 10^100) * (p.L:ℝ)^36 * (p.B:ℝ)^6 * p.mass := by rw [he]; ring
    _ ≤ p.factor * p.mass := by
      unfold factor
      have := p.mass_nn
      gcongr
      norm_num

private theorem interior_factor (i : ℕ) (hi : i < p.T) :
    p.cap i ≤ p.factor * ((p.B:ℝ)^(4*(i:ℝ)+6) *
      ((nnz p.A:ℝ)/(p.B:ℝ)^((i:ℝ)^2) + Real.sqrt p.mass ^ 2)) := by
  have hρ : p.ρ i = (p.B:ℝ)^((i:ℝ)^2) := by
    rw [ρ, Schedule.rhoN_early p.Bgt hi, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_pow]
  have he : (p.B:ℝ)^(4*(i:ℝ)+6) = (p.B:ℝ)^(4*i+6) := by
    rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [cap, insideCap, hρ, he, Real.sq_sqrt p.mass_nn, mul_assoc]
  exact mul_le_mul p.cap_factor (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (le_add_of_nonneg_left (by positivity))) (by positivity))
    (by positivity) p.factor_nn

private theorem quota_edge (i : ℕ) (hi : i < p.T) :
    p.quota (p.T-i) ≤ (p.B:ℝ) *
      Real.sqrt (ChainCost.rho p.B p.R (i+1) / ChainCost.rho p.B p.R i) *
        (p.cap i + p.quota (p.T-(i+1))) := by
  rw [← Schedule.rhoN_cast, ← Schedule.rhoN_cast, show p.T-i = p.T-(i+1)+1 by omega, quota]
  dsimp only
  rw [show p.T-(p.T-(i+1)+1) = i by omega]
  exact le_rfl

/-- Use the analytical recurrence with effective squared width N/R + k². -/
private theorem unrolled :
    p.quota p.T ≤ ((p.T:ℝ)+1) * p.factor *
      ((p.B:ℝ)^26 * (nnz p.A:ℝ) +
        Real.sqrt p.R * (p.B:ℝ)^(5*(p.T:ℝ)+7) * p.mass) := by
  have ht : p.quota (p.T-p.T) ≤ p.factor * Real.sqrt p.mass ^ 2 := by
    rw [Nat.sub_self, Real.sq_sqrt p.mass_nn]
    exact p.top_factor
  have h := ChainCost.unroll (w := p.cap) (t := fun i => p.quota (p.T-i))
    p.realB p.realR (Nat.cast_nonneg (nnz p.A)) p.factor_nn
    p.quota_edge p.interior_factor ht
  simpa only [Nat.sub_zero, Real.sq_sqrt p.mass_nn] using h

private theorem depth_factor :
    Real.sqrt p.R * (p.B:ℝ)^(5*(p.T:ℝ)+7) ≤ (p.R:ℝ)*(p.B:ℝ)^26 := by
  have hh : (p.B:ℝ)^(((p.T:ℝ)-1)^2) ≤ p.R := Schedule.depth_rpow p.Bgt p.Rgt
  have hd := ChainCost.absorb_depth p.realB (by norm_num : (0:ℝ) < 1/2) hh
  have he : (p.B:ℝ)^((12:ℝ)+25/(4*(1/2))) ≤ (p.B:ℝ)^26 := by
    rw [← Real.rpow_natCast (p.B:ℝ) 26]
    exact Real.rpow_le_rpow_of_exponent_le p.realB (by norm_num)
  refine (mul_le_mul_of_nonneg_left (hd.trans
    (mul_le_mul_of_nonneg_left he (by positivity))) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← Real.sqrt_eq_rpow, ← mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem mass_charge :
    (p.R:ℝ) * p.κ * p.mass ≤ (nnz p.A:ℝ) * p.κ + 4 * (p.k:ℝ)^3 := by
  have hR : 0 < (p.R:ℝ) := lt_of_lt_of_le zero_lt_one p.realR
  have he : (p.R:ℝ)*p.κ*((nnz p.A:ℝ)/p.R) = (nnz p.A:ℝ)*p.κ := by field_simp
  rw [mass, mul_add, he]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right p.cut_high (sq_nonneg (p.k:ℝ))).trans_eq
    (by ring))

private theorem main_charge :
    p.κ * ((p.B:ℝ)^26 * (nnz p.A:ℝ) +
        Real.sqrt p.R * (p.B:ℝ)^(5*(p.T:ℝ)+7) * p.mass) ≤
      5 * (p.B:ℝ)^26 * ((nnz p.A:ℝ)*p.κ + (p.k:ℝ)^3) := by
  have hk := p.realκ
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right p.depth_factor p.mass_nn)) hk).trans ?_
  calc
    _ = (p.B:ℝ)^26 * ((nnz p.A:ℝ) * p.κ + (p.R:ℝ)*p.κ * p.mass) := by ring
    _ ≤ (p.B:ℝ)^26 * (5 * ((nnz p.A:ℝ)*p.κ + (p.k:ℝ)^3)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [p.mass_charge, mul_nonneg (Nat.cast_nonneg (nnz p.A)) hk,
        pow_nonneg (Nat.cast_nonneg (α := ℝ) p.k) 3]
    _ = _ := by ring


private theorem base_upper : (p.B:ℝ) ≤ 10^14 * (p.L:ℝ)^2 := by
  have hb : (p.B:ℝ) ≤ 4 * (2000000 * (p.L:ℝ))^2 := by
    exact_mod_cast (Schedule.base_spec (by decide : 2 ≤ 2000000) p.hl).2.2.le
  refine hb.trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

private theorem overhead :
    ((p.T:ℝ)+1) * p.factor * (5 * (p.B:ℝ)^26) ≤ 10^2000 * (p.L:ℝ)^200 := by
  have ht : (p.T:ℝ)+1 ≤ 2*(p.L:ℝ) := by
    linarith only [show (p.T:ℝ) ≤ p.L by exact_mod_cast p.Tle, p.realL]
  calc
    _ ≤ 2 * (p.L:ℝ) * p.factor * (5 * (p.B:ℝ)^26) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht p.factor_nn) (by positivity)
    _ = (10:ℝ)^103 * (p.L:ℝ)^37 * (p.B:ℝ)^32 := by unfold factor; ring
    _ ≤ (10:ℝ)^103 * (p.L:ℝ)^37 * (10^14 * (p.L:ℝ)^2)^32 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) p.base_upper 32)
        (by positivity)
    _ = (10:ℝ)^(103+14*32) * (p.L:ℝ)^(37+2*32) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add, ← mul_mul_mul_comm]
    _ ≤ _ := mul_le_mul
      (pow_le_pow_right₀ (by norm_num) (by decide : 103+14*32 ≤ 2000))
      (pow_le_pow_right₀ p.realL (by decide : 37+2*32 ≤ 200)) (by positivity) (by positivity)

/-- Every suffix may be applied κ times within the common envelope. -/
theorem quota_bound (r : ℕ) (hr : r ≤ p.T) : p.κ * p.quota r ≤ p.limit := by
  have hk := p.realκ
  have ht := (p.quota_mono hr).trans p.unrolled
  refine (mul_le_mul_of_nonneg_left ht hk).trans ?_
  rw [mul_left_comm p.κ]
  refine (mul_le_mul_of_nonneg_left p.main_charge
    (mul_nonneg (by positivity) p.factor_nn)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right p.overhead (by positivity)

/-- Building the filtered terminal level permits k calls at the
terminal quota, with no factor κ multiplying these construction calls. -/
theorem setup_bound : (p.k:ℝ)*p.quota 0 ≤ p.limit := by
  have hk := p.realκ
  have hm : (p.k:ℝ) * p.mass ≤ 5 * ((nnz p.A:ℝ)*p.κ + (p.k:ℝ)^3) := by
    refine ((mul_le_mul_of_nonneg_right p.cut_low p.mass_nn).trans p.mass_charge).trans ?_
    linarith only [mul_nonneg (Nat.cast_nonneg (nnz p.A)) hk,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) p.k) 3]
  have hs : p.factor * 5 ≤ 10^2000 * (p.L:ℝ)^200 := by
    refine le_trans ?_ p.overhead
    exact mul_le_mul (le_mul_of_one_le_left p.factor_nn
      (le_add_of_nonneg_left (Nat.cast_nonneg p.T)))
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ p.realB))
      (by norm_num) (mul_nonneg (by positivity) p.factor_nn)
  refine (mul_le_mul_of_nonneg_left p.top_factor (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hm p.factor_nn).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

#print axioms quota_bound
#print axioms setup_bound

end KE01.TracePower.Early.Params
