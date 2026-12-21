module
public import SP03.QuartetGrowth
public import SP03.SliceTail

/-! Exponential bound on the small limiting ranks from the four-step recurrence. -/
@[expose] public section
noncomputable section
namespace SP03.Quartet
open Matrix PrimeLift PrimeFiber Matching

open Series Filter Topology
variable {m r k : ℕ}

theorem estimate (h : 6*r^2 ≤ 3*m) :
    (2^m * weight m r)^4 ≤ 16384^m*m^(6*r^2) := by
  have i : r ≤ m := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) r]
  have q : centreCount m r ≤ (8*m*r)^(r^2) := by
    apply le_trans _ (Gauge.Slice.growth i)
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have v : (8*m*r)^2 ≤ 64*m^3 := by
    calc
      _ = 64*m^2*r^2 := by ring
      _ ≤ 64*m^2*m := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  rw [weight_centre]
  have e : 2^m*(2^(m-r)*centreCount m r) ≤ 4^m*(8*m*r)^(r^2) := by
    rw [← mul_assoc,show (4:ℕ)=2*2 by rfl,mul_pow]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.sub_le _ _))) q
  calc
    _ ≤ (4^m*(8*m*r)^(r^2))^4 := Nat.pow_le_pow_left e _
    _ = 256^m*((8*m*r)^2)^(2*r^2) := by
      rw [mul_pow,pow_right_comm,← pow_mul,← pow_mul,Nat.mul_comm (r^2) 4,← pow_mul,← mul_assoc 2,pow_mul 4]
      rfl
    _ ≤ 256^m*(64*m^3)^(2*r^2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v _)
    _ = 256^m*64^(2*r^2)*m^(6*r^2) := by
      rw [mul_pow,← pow_mul,show 3*(2*r^2)=6*r^2 by ring,mul_assoc]
    _ ≤ 256^m*64^m*m^(6*r^2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by omega)))
    _ = _ := by rw [← mul_pow]; rfl

theorem small (p : 0 < k) (s : 16384^k ≤ m) (l : k*(6*r^2)+m ≤ k*(3*m)) :
    2^m * weight m r ≤ edDegree m := by
  have g : 6*r^2 ≤ 3*m := Nat.le_of_mul_le_mul_left (by omega : k*(6*r^2) ≤ k*(3*m)) p
  have b : 0 < m := lt_of_lt_of_le (by positivity) s
  have a : m^(3*m) ≤ edDegree m^4 := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide : 0<3)) m).trans (growth m)
  apply (Nat.pow_le_pow_iff_left (show 4*k ≠ 0 by positivity)).mp
  rw [pow_mul,pow_mul]
  calc
    _ ≤ (16384^m*m^(6*r^2))^k := Nat.pow_le_pow_left (estimate g) _
    _ = (16384^k)^m*m^(k*(6*r^2)) := by
      rw [mul_pow,pow_right_comm,← pow_mul m,mul_comm _ k]
    _ ≤ m^m*m^(k*(6*r^2)) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left s _)
    _ ≤ (m^(3*m))^k := by
      rw [← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right b (by rw [mul_comm _ k]; omega)
    _ ≤ _ := Nat.pow_le_pow_left a _
def cutoff (k m : ℕ) := Finset.univ.filter
  (fun r : Fin (m+1) => k*(6*r.val^2)+m ≤ k*(3*m))

theorem cutoff_bound (p : 0 < k) (s : 16384^k ≤ m) :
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
  filter_upwards [eventually_ge_atTop (16384^k)] with m s
  have d : 0 < (edDegree m:ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) (power_lower m)
  apply (div_le_div_iff₀ d (by positivity : (0:ℝ)<2^m)).mpr
  rw [mul_comm]
  exact_mod_cast cutoff_bound p s


end SP03.Quartet
