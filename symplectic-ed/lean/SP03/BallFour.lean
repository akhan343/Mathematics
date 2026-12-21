module
public import SP03.BallData
public import SP03.BallTapeSound

/-! Checked scalar table, with separate statements for the unformalized row calculations. -/
@[expose] public section
noncomputable section
namespace SP03.Ball.Tape

variable {U : ComplexMat 4} {w : Odd.Recursion.Weights 3}

/-- The exact integers from the external check pass all scalar and gap tests. -/
theorem scalars :
    table.length=31318 ∧ (∀ z∈table, safe z) ∧
      table.Pairwise (fun z w => before (upper z) w) :=
  ⟨verified.size,verified.good,verified.order⟩

/-- A simultaneous realization of the row bounds yields the following lower bound.
The condition involves no root-count assumptions. -/
theorem rank_four (e : Input U table) : 31318 ≤ edDegree 4 :=
  count verified e

theorem odd (e : Input U table) (i : AlgebraicIndependent ℚ w) :
    14571 ≤ Odd.Recursion.remainder w := by
  have d := Odd.Recursion.degree i
  rw [show 3+1=4 by decide,Triple.Triangle.ed_three] at d
  have v := rank_four e
  omega

theorem sharp_lower (e : Input U table) : 31318 ≤ edDegree 4 := by
  obtain ⟨u,h,_,_⟩ := independent_on_open (P:=fun _ : Odd.Recursion.Weights 3 => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  have d := Odd.Recursion.degree h
  rw [show 3+1=4 by decide,Triple.Triangle.ed_three] at d
  have v := odd e h
  omega

end SP03.Ball.Tape
end
