module
public import SP03.FlagIndex

/-! Identifying the two required coefficients with signed counts of normalized critical tensors and their fixed extensions. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

open Merge

theorem compare {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U)) (v : Choices U) :
    index v 3=target 3 ∧ index v 4=target 4 := by
  rw [index_eq a,index_eq a,targets.2.2.1,targets.2.2.2]
  have b : (lists 3 2).card=60 ∧ (lists 2 1).card=12 ∧ (lists 1 0).card=1 ∧
      (lists 3 3).card=8 ∧ (lists 2 2).card=4 ∧ (lists 1 1).card=2 ∧ (lists 0 0).card=1 := by
    decide +kernel
  rcases b with ⟨b1,b2,b3,b4,b5,b6,b7⟩
  norm_num [Finset.sum_range_succ,(end_counts 4).2,Gauge.Plane.four_exact,b1,b2,b3,b4,b5,b6,b7]
  constructor <;> ring

theorem measured {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U)) (v : Choices U) :
    (edDegree 4 : ℤ) = 23184 + (4*index v 3 - index v 4) := by
  rw [(compare a v).1,(compare a v).2,matrix_identity]

theorem measured_odd {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U)) (v : Choices U)
    {w : Odd.Recursion.Weights 3} (g : AlgebraicIndependent ℚ w) :
    2*(Odd.Recursion.remainder w : ℤ) = 21008 + (4*index v 3-index v 4) := by
  have h := measured a v
  have q := Odd.Recursion.degree g
  rw [Triple.Triangle.ed_three,show 3+1=4 by decide] at q
  omega

def Match {U : ComplexMat 4} (v : Choices U) (r : ℕ) : Prop :=
  Leading (Form.function r) (exponent r) (index v r)

theorem identify {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U)) (v : Choices U) :
    (Match v 3 ↔ Localizes 3) ∧ (Match v 4 ↔ Localizes 4) := by
  simp only [Match,(compare a v).1,(compare a v).2,Localizes,iff_self,and_self]

theorem from_index {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U)) {v : Choices U}
    (h : Match v 3) (k : Match v 4) {w : Odd.Recursion.Weights 3}
    (p : AlgebraicIndependent ℚ w) :
    Odd.Recursion.remainder w=14608 ∧ GenericCount 4 31392 ∧
      ¬(∀ n, 1 ≤ n → GenericCount n (prediction n)) := by
  have u := (identify a v).1.mp h
  have z := (identify a v).2.mp k
  exact ⟨q3_from_localization u z p,conclusion u z⟩

end SP03.Series.Flags
end
