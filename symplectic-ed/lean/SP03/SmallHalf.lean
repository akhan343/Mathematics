module
public import SP03.SmallParity
public import SP03.BallFour

/-! The remaining count in pairs, with the separate input for the external data. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small

variable {U V : ComplexMat 4} {w : Odd.Recursion.Weights 3}

def pairs (V : ComplexMat 4) :=
  strata V 1 + strata V 2 / 2 + poles V 2 / 2 + poles V 3 / 2 + poles V 4 / 2

theorem twice_pairs (a : AlgebraicIndependent ℚ (flat V)) :
    rest V = 2 * pairs V := by
  obtain ⟨x,h⟩ := strata_even a (by decide) 2
  obtain ⟨y,i⟩ := poles_even a 2
  obtain ⟨z,j⟩ := poles_even a 3
  obtain ⟨t,k⟩ := poles_even a 4
  rw [four_split a,pairs]
  omega

theorem pairs_odd (a : AlgebraicIndependent ℚ (flat V))
    (i : AlgebraicIndependent ℚ w) : pairs V = 1072 + Odd.Recursion.remainder w := by
  have h := four_odd a i
  rw [twice_pairs a] at h
  omega

theorem integral_iff_pairs (a : AlgebraicIndependent ℚ (flat V)) (v : Flags.Choices V) :
    Merge.Integral v ↔ pairs V=15680 := by
  rw [integral_iff a v,twice_pairs a]
  omega

theorem pairs_lower (a : AlgebraicIndependent ℚ (flat V))
    (e : Ball.Tape.Input U Ball.Tape.table) : 15643 ≤ pairs V := by
  have h := Ball.Tape.rank_four e
  rw [four_total a,twice_pairs a] at h
  omega

end SP03.Series.Small
end
