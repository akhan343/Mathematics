module
public import SP03.PackResults
public import SP03.PackPath
public import SP03.PackDecode
public import SP03.MergeJoint

/-! Exact unconditional convergence for both symbolic rational functions in equation (14.6). -/
@[expose] public section
namespace SP03.Merge.Pack
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

set_option exponentiation.threshold 17000
open Polynomial
noncomputable section

open Filter Topology

theorem ready3 : Enough (function 3) 25 1056 := by
  rw [collected3]
  decide +kernel

theorem ready4 : Enough (function 4) 21 (-3984) := by
  rw [collected4]
  decide +kernel

theorem leading3 : Leading (Form.function 3) 25 1056 :=
  (function_ok 3).decode_jet (by decide) ready3

theorem leading4 : Leading (Form.function 4) 21 (-3984) :=
  (function_ok 4).decode_jet (by decide) ready4

theorem third : Tendsto (unscaled (Form.function 3) 25) (𝓝[≠] 0) (𝓝 1056) := by
  simpa only [Int.cast_ofNat] using (leading_iff _ _ _).mp leading3

theorem fourth : Tendsto (unscaled (Form.function 4) 21) (𝓝[≠] 0) (𝓝 (-3984)) := by
  simpa only [Int.cast_neg,Int.cast_ofNat] using (leading_iff _ _ _).mp leading4

/-- The entire left-hand side of (14.6), including cancellation of all poles. -/
theorem difference_limit : Tendsto difference (𝓝[≠] 0) (𝓝 8208) := by
  have t := (third.const_mul (4:ℂ)).sub fourth
  rw [show (4:ℂ)*1056 - -3984 = 8208 by norm_num] at t
  exact t

theorem joint_jet : Leading joint 25 8208 := by
  rw [leading_iff,Int.cast_ofNat]
  exact difference_limit.congr' difference_eq

theorem limit_iff (z : ℤ) :
    Tendsto difference (𝓝[≠] 0) (𝓝 (z:ℂ)) ↔ z = 8208 := by
  constructor
  · intro h
    exact_mod_cast tendsto_nhds_unique h difference_limit
  · rintro rfl
    simpa only [Int.cast_ofNat] using difference_limit

end
end SP03.Merge.Pack
