module
public import SP03.MergeDigits
public import SP03.MergeWeights
public import SP03.OddAll

/-! The remaining two geometric identities as explicit divisibilities in ℤ[X]. The arithmetic has no geometric axioms. -/
@[expose] public section
namespace SP03.Merge
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000


noncomputable section
open Series Series.Gauge.Plane

/-- The signed input required from the matrix problem. -/
def target (r : ℕ) := bundle 4 r (raw 4)

theorem targets :
    target 1 = 8 ∧ target 2 = -280 ∧
    target 3 = (centreCount 4 3 : ℤ) - 5760 ∧
    target 4 = 2*(centreCount 4 3 : ℤ) - (centreCount 4 4 : ℤ) - 2016 := by
  norm_num [target, bundle,raw,Finset.sum_range_succ,Nat.choose,(end_counts 4).2,four_exact]
  constructor <;> ring

theorem matrix_identity : (edDegree 4 : ℤ) = 23184 + (4*target 3 - target 4) := by
  have v := four_bundle_identity (raw_valid 4)
  change (edDegree 4 : ℤ) = 16-(target 4-4*target 3+48*target 2-1216*target 1) at v
  rw [targets.1,targets.2.1] at v
  omega

/-- The open proof obligations. The left side is the actual symbolic path
function, the right side uses the original generic matrix counts. -/
def Localizes (r : ℕ) := Leading (Form.function r) (exponent r) (target r)

theorem degree_from_localization (a : Localizes 3) (b : Localizes 4) :
    edDegree 4 = 31392 := by
  have v := matrix_identity
  have f := coefficient_three a
  have g := coefficient_four b
  have c := (Int.ModEq.refl (23184:ℤ)).add ((f.mul_left 4).sub g)
  rw [← v] at c
  have top := rank_four_symmetry
  change (edDegree 4:ℤ) % 4294967297 = 31392 at c
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at c
  omega

theorem central_from_localization (a : Localizes 3) (b : Localizes 4) :
    centreCount 4 3=6816 ∧ centreCount 4 4=15600 := by
  have g := (remaining_four _).mp (generic_iff_degree.mpr (degree_from_localization a b))
  have f := (coefficient_three a).add (Int.ModEq.refl (5760:ℤ))
  rw [targets.2.2.1, sub_add_cancel] at f
  change (centreCount 4 3:ℤ) % 4294967297 = 6816 at f
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at f
  omega

theorem q3_from_localization (a : Localizes 3) (b : Localizes 4)
    {w : Odd.Recursion.Weights 3} (i : AlgebraicIndependent ℚ w) :
    Odd.Recursion.remainder w=14608 :=
  (Odd.Recursion.four i).mp (generic_iff_degree.mpr (degree_from_localization a b))

theorem conclusion (a : Localizes 3) (b : Localizes 4) :
    GenericCount 4 31392 ∧ ¬ (∀ n, 1 ≤ n → GenericCount n (prediction n)) := by
  have v := generic_iff_degree.mpr (degree_from_localization a b)
  exact ⟨v, incompatible v⟩

end

end SP03.Merge
