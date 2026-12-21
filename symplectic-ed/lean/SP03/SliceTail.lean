module
public import SP03.FourCentres
public import SP03.MatchingCount
public import SP03.CollisionProduct
public import SP03.GaugeTail
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Limiting ranks up to a growing threshold have exponentially small total weight. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice
open Matrix

open Filter Topology
variable {m r k : ℕ}

theorem collision_bound : 2416 ≤ collisionCount 4 := by
  rw [collision_four]
  have := Four.four.1
  have := centre_four_paired.2.1
  omega

theorem matching_square (m : ℕ) : 3^m * m.factorial ≤ Matching.lower m ^ 2 := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m b _ =>
    have t : (m+2)*9 ≤ 64*(m+1) := by omega
    calc
      _ = (3^m*m.factorial)*(m+1)*((m+2)*9) := by
        rw [Nat.factorial_succ,Nat.factorial_succ,pow_add]; ring
      _ ≤ (Matching.lower m^2)*(m+1)*(64*(m+1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ b) t
      _ = ((m+1)*(8*Matching.lower m))^2 := by ring
      _ ≤ Matching.lower (m+2)^2 := Nat.pow_le_pow_left (Nat.le_add_left _ _) _

theorem degree_square (m : ℕ) : m^m ≤ edDegree m ^ 2 := by
  have h : (m:ℝ)^m ≤ 3^m*m.factorial := by
    apply (div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ))).mp
    refine (Real.pow_div_factorial_le_exp _ (by positivity) m).trans ?_
    rw [← mul_one (m:ℝ),Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _
  exact (show m^m ≤ 3^m*m.factorial by exact_mod_cast h).trans
    ((matching_square m).trans (Nat.pow_le_pow_left (Matching.degree_lower m) _))

theorem estimate (h : 3*r^2 ≤ m) :
    weight m r ^ 2 ≤ 16^m*m^(3*r^2) := by
  have i : r ≤ m := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) r]
  have q : centreCount m r ≤ (8*m*r)^(r^2) := by
    apply le_trans _ (growth i)
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have v : (8*m*r)^2 ≤ 64*m^3 := by
    calc
      _ = 64*m^2*r^2 := by ring
      _ ≤ 64*m^2*m := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  rw [weight_centre]
  calc
    _ ≤ (2^m*(8*m*r)^(r^2))^2 := Nat.pow_le_pow_left
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) q) _
    _ = 4^m*((8*m*r)^2)^(r^2) := by rw [mul_pow,pow_right_comm,pow_right_comm (8*m*r)]; rfl
    _ ≤ 4^m*(64*m^3)^(r^2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v _)
    _ = 4^m*4^(3*r^2)*m^(3*r^2) := by
      rw [mul_pow,← pow_mul,pow_mul 4,mul_assoc]; norm_num
    _ ≤ 4^m*4^m*m^(3*r^2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) h))
    _ = _ := by rw [← mul_pow]; rfl

theorem small (p : 0 < k) (s : 64^k ≤ m) (l : k*(3*r^2)+m ≤ k*m) :
    2^m * weight m r ≤ edDegree m := by
  have g : 3*r^2 ≤ m := Nat.le_of_mul_le_mul_left (by omega : k*(3*r^2) ≤ k*m) p
  have b : 0 < m := lt_of_lt_of_le (by positivity) s
  apply (Nat.pow_le_pow_iff_left (show 2*k ≠ 0 by positivity)).mp
  rw [pow_mul,pow_mul,mul_pow]
  calc
    _ ≤ ((2^m)^2*(16^m*m^(3*r^2)))^k :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (estimate g)) _
    _ = (64^k)^m*m^(k*(3*r^2)) := by
      rw [pow_right_comm 2,← mul_assoc,← mul_pow,mul_pow,pow_right_comm,← pow_mul m,mul_comm _ k]
      norm_num
    _ ≤ m^m*m^(k*(3*r^2)) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left s _)
    _ ≤ (m^m)^k := by
      rw [← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right b (by rw [mul_comm m k]; omega)
    _ ≤ _ := Nat.pow_le_pow_left (degree_square m) _

def cutoff (k m : ℕ) := Finset.univ.filter
  (fun r : Fin (m+1) => k*(3*r.val^2)+m ≤ k*m)

theorem cutoff_bound (p : 0 < k) (s : 64^k ≤ m) :
    2^m * (∑ r ∈ cutoff k m, weight m r.val) ≤ (m+1)*edDegree m := by
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_card_nsmul _ _ _ (fun i h => small p s
    (Finset.mem_filter.mp h).2)) ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ (cutoff k m))

theorem vanishing_share (k : ℕ) (p : 0 < k) :
    Tendsto (fun m => (∑ r ∈ cutoff k m, (weight m r.val:ℝ)) / edDegree m)
      atTop (𝓝 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (r:=(2:ℝ)) (by norm_num)
  have l := tendsto_pow_const_div_const_pow_of_one_lt 0 (r:=(2:ℝ)) (by norm_num)
  have g : Tendsto (fun m : ℕ => ((m:ℝ)+1)/2^m) atTop (𝓝 0) := by
    simpa [add_div] using h.add l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop (64^k)] with m s
  have d : 0 < (edDegree m:ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) (power_lower m)
  apply (div_le_div_iff₀ d (by positivity : (0:ℝ)<2^m)).mpr
  rw [mul_comm]
  exact_mod_cast cutoff_bound p s

end SP03.Series.Gauge.Slice
end
