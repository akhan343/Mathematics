module
public import SP03.PackLimits
public import SP03.FlagMeasure

/-! Exact equivalences for the signed critical index in (14.6). These use the independent analytic limit calculation. -/
@[expose] public section
namespace SP03.Merge.Pack
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

set_option exponentiation.threshold 17000
open Polynomial
noncomputable section

open Filter Topology Series Series.Flags

variable {U : ComplexMat 4}

theorem integral_iff (v : Choices U) :
    Integral v ↔ 4*index v 3 - index v 4 = 8208 :=
  limit_iff _

theorem fixed_iff (a : AlgebraicIndependent ℚ (flat U)) (v : Choices U) :
    Tendsto difference (𝓝[≠] 0) (𝓝 ((4*fixedIndex v 3-fixedIndex v 4:ℤ):ℂ)) ↔
      Integral v := by
  rw [fixed_index a,fixed_index a]; rfl

theorem integral_iff_degree (a : AlgebraicIndependent ℚ (flat U)) (v : Choices U) :
    Integral v ↔ GenericCount 4 31392 := by
  rw [integral_iff,generic_iff_degree]
  have h := measured a v
  omega

theorem fixed_iff_odd (a : AlgebraicIndependent ℚ (flat U)) (v : Choices U)
    {w : Odd.Recursion.Weights 3} (i : AlgebraicIndependent ℚ w) :
    Tendsto difference (𝓝[≠] 0) (𝓝 ((4*fixedIndex v 3-fixedIndex v 4:ℤ):ℂ)) ↔
      Odd.Recursion.remainder w=14608 :=
  (fixed_iff a v).trans ((integral_iff_degree a v).trans (Odd.Recursion.four i))

theorem integral_iff_centres (a : AlgebraicIndependent ℚ (flat U)) (v : Choices U) :
    Integral v ↔ 2*centreCount 4 3+centreCount 4 4=29232 := by
  rw [integral_iff,(compare a v).1,(compare a v).2,targets.2.2.1,targets.2.2.2]
  omega

theorem localizes_iff :
    (Localizes 3 ∧ Localizes 4) ↔ (centreCount 4 3=6816 ∧ centreCount 4 4=15600) := by
  constructor
  · exact fun h => central_from_localization h.1 h.2
  rintro ⟨h,k⟩
  rw [Localizes,Localizes,targets.2.2.1,targets.2.2.2,h,k]
  exact ⟨leading3,leading4⟩

/-- The discrepancy itself has an exact complex limit. -/
theorem discrepancy (a : AlgebraicIndependent ℚ (flat U)) (v : Choices U)
    {w : Odd.Recursion.Weights 3} (i : AlgebraicIndependent ℚ w) :
    Tendsto (fun t => difference t - ((4*fixedIndex v 3-fixedIndex v 4:ℤ):ℂ))
      (𝓝[≠] 0) (𝓝 (2*(14608-(Odd.Recursion.remainder w:ℂ)))) := by
  have h : 8208 - (4*fixedIndex v 3-fixedIndex v 4) =
      2*(14608-(Odd.Recursion.remainder w:ℤ)) := by
    have g := fixed_odd a v i; omega
  have e := congrArg (fun z : ℤ => (z:ℂ)) h
  push_cast at e
  rw [← e]
  simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using
    difference_limit.sub_const ((4*fixedIndex v 3-fixedIndex v 4:ℤ):ℂ)

end
end SP03.Merge.Pack
