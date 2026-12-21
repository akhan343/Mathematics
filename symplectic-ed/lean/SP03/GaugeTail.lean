module
public import SP03.GaugeCertificate
public import SP03.Blocks
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Any bounded set of limiting ranks has asymptotically zero share
of the generic fibre. The denominator is the actual ED degree. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge
open Filter Topology

theorem fraction_bound {r m : ℕ} (h : r ≤ m) (v : 1 ≤ m) :
    (weight m r : ℝ)/edDegree m ≤
      ((8*r+1:ℕ) : ℝ)^(2*r^2)*((m:ℝ)^(2*r^2)/2^m) := by
  let k := 2*r^2
  have b : 8*m*r+1 ≤ (8*r+1)*m := by
    rw [add_mul,one_mul,mul_right_comm]
    exact Nat.add_le_add_left v _
  have t : weight m r ≤ 2^m*((8*r+1)*m)^k := by
    rw [weight_centre]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      ((growth h).trans (Nat.pow_le_pow_left b _))
  have d : (4:ℝ)^m ≤ edDegree m := by exact_mod_cast power_lower m
  calc
    _ ≤ (2:ℝ)^m*(((8*r+1:ℕ) : ℝ)*m)^k/4^m :=
      div_le_div₀ (by positivity) (by exact_mod_cast t) (by positivity) d
    _ = _ := by
      rw [show (4:ℝ)=2*2 by norm_num,mul_pow (2:ℝ),mul_pow]
      unfold k
      field_simp

theorem fixed_rank (r : ℕ) :
    Tendsto (fun m => (weight m r : ℝ)/edDegree m) atTop (𝓝 0) := by
  have t := (tendsto_pow_const_div_const_pow_of_one_lt (2*r^2) (r:=2) (by norm_num)).const_mul
    (((8*r+1:ℕ) : ℝ)^(2*r^2))
  rw [mul_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
  · exact Eventually.of_forall fun m => by positivity
  · filter_upwards [eventually_ge_atTop r,eventually_ge_atTop 1] with m u v
    exact fraction_bound u v

theorem bounded_ranks (s : Finset ℕ) :
    Tendsto (fun m => (∑ r ∈ s, (weight m r : ℝ))/edDegree m) atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero,Finset.sum_div] using
    tendsto_finsetSum s (fun r _ => fixed_rank r)

end SP03.Series.Gauge
end
