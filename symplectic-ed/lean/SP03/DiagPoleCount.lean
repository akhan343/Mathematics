module
public import SP03.DiagPoleLoss
public import SP03.DiagLossRegular
public import SP03.DiagLossScalar

/-! The strict regular-point gap and improved bounds require no finiteness of the diagonal fiber. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPole
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 2500000

open Triple.FourSplit Triple.Census Module DiagonalLoss Odd.Recursion
variable {d : I → ℂ}

theorem regular_gap (v : AlgebraicIndependent ℚ d) :
    Nat.card (Reg d) + 2 ≤ edDegree 4 ∧
    (GenericCount 4 31392 → Census32.units d ≤ 750 ∧ 32 ≤ Census32.deficit d) :=
  (DiagonalLoss.rank_four v (not_integral v)).2

theorem rank_four : 7874 ≤ edDegree 4 := by
  obtain ⟨U,a,_⟩ := witnesses 4
  have v := a.comp (fun i : I => (i,i)) (by intro i j h; exact congrArg Prod.fst h)
  exact (DiagonalLoss.rank_four v (not_integral v)).1

theorem remainder_bound {w : Weights 3} (i : AlgebraicIndependent ℚ w) :
    2849 ≤ remainder w := by
  have g := Odd.Recursion.degree i
  rw [Triple.Triangle.ed_three,show 3+1=4 by decide] at g
  have e := rank_four
  omega

theorem remainder_strict (v : AlgebraicIndependent ℚ d)
    {w : Weights 3} (i : AlgebraicIndependent ℚ w) :
    2401 + 16 * finrank ℂ (mirrorMinus d) ≤ remainder w := by
  by_cases h : 0 < finrank ℂ (mirrorMinus d)
  · have f := (Diagonal.finite_iff_positive v).mpr h
    have e := (strict v f).1
    have k := (correction_thirty_two v f i).1
    omega
  have e := remainder_bound i
  omega

theorem packet_gap (v : AlgebraicIndependent ℚ d) (a : Diagonal.PacketBounds d) :
    30882 ≤ edDegree 4 ∧ (GenericCount 4 31392 →
      Census32.U d=8 ∧ Census32.V d ≤ 28 ∧ Census32.W d ≤ 23 ∧ Census32.Z d ≤ 326 ∧
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 16 ∧ Nat.card (Reg d) + 32*k = 31392) := by
  have b := regular_gap v
  have e := Census32.thirty_two v
  obtain ⟨_,_,_,_⟩ := a
  unfold Census32.units at b e
  rw [generic_iff_degree] at b ⊢
  constructor
  · omega
  intro g
  exact ⟨by omega, by omega, by omega, by omega, (31392-Nat.card (Reg d))/32, by omega⟩

end SP03.Series.DiagPole
end
