module
public import SP03.JetCount
public import SP03.FlowModuli

/-! The direction of the inequality in (14.6) and the exact role of a complementary bound. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 3500000

open DiagPhase DiagPhase.FlowPole DiagonalLoss Triple.Census Triple.FourSplit
open Flags
variable {d : Idx 4 → ℂ} {U : ComplexMat 4} {w : Odd.Recursion.Weights 3}

theorem centre_lower : 29232 ≤ 2 * centreCount 4 3 + centreCount 4 4 := by
  have x := (Gauge.Plane.remaining_four _).mp (degree_spec 4)
  have y := Jet.degree_lower
  omega

theorem index_lower (a : AlgebraicIndependent ℚ (flat U)) (v : Flags.Choices U) :
    8208 ≤ 4*Flags.index v 3 - Flags.index v 4 ∧
    8208 ≤ 4*fixedIndex v 3 - fixedIndex v 4 := by
  rw [fixed_index a,fixed_index a]
  have h := measured a v
  have b := Jet.degree_lower
  constructor <;> omega

theorem exact_iff_ceiling : GenericCount 4 31392 ↔ edDegree 4 ≤ 31393 := by
  rw [generic_iff_degree]
  obtain ⟨n,h⟩ := degree_even (m:=4) (by decide)
  have b := Jet.degree_lower
  omega

theorem equation_iff (a : AlgebraicIndependent ℚ (flat U)) (v : Flags.Choices U) :
    Merge.Integral v ↔ 4*fixedIndex v 3 - fixedIndex v 4 ≤ 8209 := by
  rw [Merge.Pack.integral_iff_degree a, exact_iff_ceiling,fixed_index a,fixed_index a]
  have h := measured a v
  omega

theorem odd_iff (a : AlgebraicIndependent ℚ w) :
    GenericCount 4 31392 ↔ Odd.Recursion.remainder w ≤ 14608 := by
  rw [Odd.Recursion.four a]
  have h := Jet.odd_lower a
  omega

theorem exact_iff_central : GenericCount 4 31392 ↔
    2 * centreCount 4 3 + centreCount 4 4 ≤ 29233 := by
  have x := (Gauge.Plane.remaining_four _).mp (degree_spec 4)
  rw [exact_iff_ceiling]
  omega

theorem from_ceiling (b : edDegree 4 ≤ 31393) :
    GenericCount 4 31392 ∧
    (∀ {d : Idx 4 → ℂ}, AlgebraicIndependent ℚ d → Finite (Fiber d) → Thirteen d) ∧
    (∀ {w : Odd.Recursion.Weights 3}, AlgebraicIndependent ℚ w → Odd.Recursion.remainder w=14608) ∧
    (∀ {U : ComplexMat 4}, AlgebraicIndependent ℚ (flat U) → ∀ v : Flags.Choices U, Merge.Integral v) ∧
    ¬(∀ m, 1 ≤ m → GenericCount m (prediction m)) := by
  have g := exact_iff_ceiling.mpr b
  exact ⟨g,fun {_} a f => (case_thirteen a f).mp g,fun {_} i => (Odd.Recursion.four i).mp g,
    fun {_} a v => (Merge.Pack.integral_iff_degree a v).mpr g,SP03.incompatible g⟩

theorem residual (a : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    (i : AlgebraicIndependent ℚ w) (u : AlgebraicIndependent ℚ (flat U)) (v : Flags.Choices U) :
    let extra := 32 * (Module.finrank ℂ (mirrorMinus d) - 750) + (loss d - 416)
    edDegree 4 = 31392 + extra ∧
    2 * Odd.Recursion.remainder w = 29216 + extra ∧
    4*fixedIndex v 3 - fixedIndex v 4 = 8208 + (extra : ℤ) ∧
    (extra=0 ↔ Thirteen d) := by
  have h := Diagonal.degree_of_positive a ((Diagonal.finite_iff_positive a).mp f)
  have m := PolynomialArc.sector a f
  have l := (regular_and_poles a).2 f
  have t := measured u v
  have g := Odd.Recursion.degree i
  rw [Triple.Triangle.ed_three,show 3+1=4 by decide] at g
  dsimp only
  rw [fixed_index u,fixed_index u,← case_thirteen a f,generic_iff_degree]
  refine ⟨by omega, by omega, by omega, by omega⟩

#print axioms centre_lower
#print axioms index_lower
#print axioms exact_iff_ceiling
#print axioms equation_iff
#print axioms odd_iff
#print axioms exact_iff_central
#print axioms from_ceiling
#print axioms residual

end SP03.Series.Jet
end
