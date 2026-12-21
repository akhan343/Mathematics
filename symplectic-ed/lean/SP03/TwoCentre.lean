module
public import SP03.TwoWeights
public import SP03.TwoGrid
public import SP03.TwoCauchy
public import SP03.ConeTransform
public import SP03.RankTwo
public import SP03.ValueDiscriminant

/-! The rank-two centre. The two geometric identifications are kept separate
from the finite arithmetic and from the generic matrix count. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Finset
variable {m : ℕ} {C : ℕ → ℤ}

theorem cone_first (h : (centreCount m 1 : ℤ) = cone m 1 C) :
    C 1 = 2 * (m:ℤ) := by
  simpa [cone, obstruction, (end_counts m).2] using h.symm

theorem bundle_first (h : coneData m C) (hm : 1 ≤ m) : bundle m 1 C = 2 * (m:ℤ) := by
  simpa [bundle] using cone_first (h 1 le_rfl hm)

theorem bundle_to_centre_two (hm : 2 ≤ m)
    (h₁ : (centreCount m 1 : ℤ) = cone m 1 C)
    (h₂ : (centreCount m 2 : ℤ) = cone m 2 C) :
    (centreCount m 2 : ℤ) =
      2*m*(4*((m:ℤ)-1)^2 - 2*((m:ℤ)-1)) - bundle m 2 C := by
  rw [h₂]
  norm_num [cone, bundle, obstruction, sum_range_succ, cone_first h₁,
    Nat.cast_sub (show 1 ≤ m by omega)]
  ring

/-- Conditional on the rank-one and rank-two cone equations and the localized
bundle identity. No numerical input for the value of the diagonal. -/
theorem two_centre_formula (hm : 2 ≤ m)
    (h₁ : (centreCount m 1 : ℤ) = cone m 1 C)
    (h₂ : (centreCount m 2 : ℤ) = cone m 2 C)
    (loc : bundle m 2 C = Two.diagonal m) :
    3*(centreCount m 2:ℤ) = 2*m*((m:ℤ)-1)*(8*(m:ℤ)^2-20*m+17) := by
  rw [bundle_to_centre_two hm h₁ h₂, loc, mul_sub, Two.diagonal_formula]
  ring

theorem two_centre_four (h : coneData 4 C) (loc : bundle 4 2 C = Two.diagonal 4) :
    centreCount 4 2 = 520 := by
  have e := two_centre_formula (by decide) (h 1 (by decide) (by decide))
    (h 2 (by decide) (by decide)) loc
  norm_num at e
  omega

theorem four_two_bundles (h : coneData 4 C) (loc : bundle 4 2 C = Two.diagonal 4) :
    (edDegree 4 : ℤ) = 23184 + 4*bundle 4 3 C - bundle 4 4 C := by
  rw [four_bundle_identity h, bundle_first h (by decide), loc, Two.diagonal_four.2.2.2]
  push_cast
  ring

theorem four_two_bundles_exact (h : coneData 4 C) (loc : bundle 4 2 C = Two.diagonal 4)
    (hi : 4*bundle 4 3 C - bundle 4 4 C = 8208) :
    GenericCount 4 31392 ∧ ¬ (∀ n, 1 ≤ n → GenericCount n (prediction n)) := by
  have k := four_two_bundles h loc
  have g : GenericCount 4 31392 := generic_iff_degree.mpr (by omega)
  exact ⟨g, incompatible g⟩

theorem four_two_bundles_mod (h : coneData 4 C) (loc : bundle 4 2 C = Two.diagonal 4)
    (hi : (4*bundle 4 3 C - bundle 4 4 C) % 5 = 3) :
    ¬ (∀ n, 1 ≤ n → GenericCount n (prediction n)) := by
  intro e
  have k := four_two_bundles h loc
  rw [(generic_iff_degree.mp (e 4 (by decide))).trans different.1] at k
  omega

theorem four_separate_counts (h : coneData 4 C) (loc : bundle 4 2 C = Two.diagonal 4) :
    (GenericCount 4 31392 ∧ collisionCount 4 = 20560) ↔
      (centreCount 4 3 = 6816 ∧ centreCount 4 4 = 15600) := by
  rw [rank_four_centres, collision_four, two_centre_four h loc]
  omega

/-- Rank four can start from the original coefficient contraction. No
all-dimension residue calculation is required for this implication. -/
theorem four_box (h : coneData 4 C) (loc : 4 * bundle 4 2 C = Two.Box.total) :
    centreCount 4 2 = 520 ∧
    (GenericCount 4 31392 ↔ 4*bundle 4 3 C - bundle 4 4 C = 8208) ∧
    (GenericCount 4 65664 ↔ 4*bundle 4 3 C - bundle 4 4 C = 42480) := by
  have e : bundle 4 2 C = Two.diagonal 4 :=
    mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0) (loc.trans Two.Box.box_agreement.1)
  have k := four_two_bundles h e
  refine ⟨two_centre_four h e, ?_⟩
  rw [generic_iff_degree, generic_iff_degree]
  omega

/-- At m=2 the centre cardinality is fixed directly by the independent
degree theorem, so the rank-two polynomial can be tested unconditionally. -/
theorem two_centre_two : centreCount 2 2 = 12 := by
  have e := (degree_centre 2).symm.trans rank_two_degree
  norm_num [Fin.sum_univ_succ, (end_counts 2).1, (end_counts 2).2] at e
  omega

theorem two_geometric_test :
    ∃ C : ℕ → ℤ, coneData 2 C ∧ bundle 2 2 C = Two.diagonal 2 := by
  refine ⟨fun i => if i=1 then 4 else -20, ?_, ?_⟩
  · intro r lo hi
    have e : r = 1 ∨ r = 2 := by omega
    rcases e with e|e <;> rw [e] <;>
      norm_num [cone, obstruction, sum_range_succ, (end_counts 2).2, two_centre_two]
  · have w := Two.diagonal_formula 2
    norm_num [bundle, sum_range_succ] at w ⊢
    omega

end SP03.Series
end
