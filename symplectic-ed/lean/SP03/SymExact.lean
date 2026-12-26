module
public import SP03.RankOne
public import SP03.RankTwo
public import SP03.PlaneDegree
public import SP03.SymInputResult
public import SP03.SymRankFiltration
public import SP03.SymRankProfile
public import SP03.SymmetricCutComparison
public import SP03.SymPowerResult
public import SP03.SymAffineNextFinal

/-! The rank-four count for the ordinary bilinear Frobenius pairing.
The proof uses the marked symmetric specialization for the upper bound
and the diagonal construction for the lower bound. -/
@[expose] public section
noncomputable section
namespace SP03
open Module Series
open SymmetricCut.Place.TracePole
set_option maxHeartbeats 3000000

/-- Both numerical bounds are attained in the marked residue algebra. -/
theorem marked_dimensions :
    Module.Finite SymRank.k SymRank.imageSpace ∧
    finrank SymRank.k SymRank.imageSpace = 3652 ∧
    finrank SymRank.k (SymRank.U SymmetricCut.Compressed.Marked.chart) = 3423 :=
  SymRank.sharp SymPower.exclusion SymAffine.Next.base SymAffine.Next.inputs

/-- The dimensions of the joint negative sector through degree four. -/
theorem marked_initial :
    finrank SymRank.k (SymAffine.sector 0) = 0 ∧
    finrank SymRank.k (SymAffine.sector 1) = 3 ∧
    finrank SymRank.k (SymAffine.sector 2) = 54 ∧
    finrank SymRank.k (SymAffine.sector 3) = 433 ∧
    finrank SymRank.k (SymAffine.sector 4) = 1854 :=
  SymAffine.sharp_initial SymAffine.High.fifth marked_dimensions.2.2

/-- The new dimensions in degrees six and seven are 220 and 9. -/
theorem marked_filtration :
    finrank SymRank.k (SymAffine.sector 6) = 3643 ∧
    ∀ d : ℕ, 7 ≤ d → SymAffine.sector d = SymRank.imageSpace :=
  SymAffine.terminal SymAffine.Next.inputs marked_dimensions.2.1 marked_dimensions.2.2

theorem SymmetricCut.joint_exact {x : SymmetricCut.Params} (a : AlgebraicIndependent ℚ x) :
    finrank ℂ (SymmetricCut.joint x) = 3652 :=
  (FiniteRows.joint_of_rank SymAffine.Next.rank a).antisymm (SymmetricCut.lower a)

/-- On a nonempty principal open subset of the complex 8 by 8 data,
the set of critical symplectic matrices has exactly 31,392 elements. -/
theorem generic_count_four : GenericCount 4 31392 :=
  FiniteRows.from_marked_rank SymAffine.Next.rank

open Matrix in
/-- Rank four with the tangent-space equation and generic quantifier expanded. -/
theorem critical_count_four :
    let I := Fin 4 ⊕ Fin 4
    let M := Matrix I I ℂ
    let J : M := Matrix.fromBlocks 0 1 (-1) 0
    ∃ p : MvPolynomial (I × I) ℂ,
      (∃ u : M, MvPolynomial.eval (fun i => u i.1 i.2) p ≠ 0) ∧
      ∀ U : M, MvPolynomial.eval (fun i => U i.1 i.2) p ≠ 0 →
        Nonempty ({X : M // Xᵀ * J * X = J ∧
          ∀ H : M, Hᵀ * J + J * H = 0 → ((U-X)ᵀ * (X*H)).trace = 0} ≃ Fin 31392) := by
  have g := generic_count_four
  unfold GenericCount critical Sp lie pairing at g
  rw [std_blocks] at g
  exact g

theorem edDegree_four : edDegree 4 = 31392 := generic_iff_degree.mp generic_count_four

/-- The first four generic counts in the displayed conjecture. -/
theorem first_four :
    GenericCount 1 4 ∧ GenericCount 2 24 ∧ GenericCount 3 544 ∧ GenericCount 4 31392 :=
  ⟨rank_one_generic,rank_two_generic,Triple.Triangle.degree_three,generic_count_four⟩

theorem rank_four_counterexample : prediction 4 = 65664 ∧ ¬ GenericCount 4 (prediction 4) :=
  ⟨different.1, fun h => different.2 (generic_unique h generic_count_four)⟩

theorem sp03_counterexample : ¬ (∀ m, 1 ≤ m → GenericCount m (prediction m)) :=
  incompatible generic_count_four

theorem rank_four_centres_sum : 2 * centreCount 4 3 + centreCount 4 4 = 29232 :=
  Gauge.Plane.alternatives.1.mp generic_count_four

theorem q_three {w : Odd.Recursion.Weights 3} (a : AlgebraicIndependent ℚ w) :
    Odd.Recursion.remainder w = 14608 :=
  (Odd.Recursion.four a).mp generic_count_four

theorem equation_14_6 {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U))
    (v : Flags.Choices U) : Merge.Integral v :=
  (Merge.Pack.integral_iff_degree a v).mpr generic_count_four

theorem index_difference {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U))
    (v : Flags.Choices U) :
    4 * Flags.index v 3 - Flags.index v 4 = 8208 ∧
    4 * Flags.fixedIndex v 3 - Flags.fixedIndex v 4 = 8208 := by
  rw [Flags.fixed_index a,Flags.fixed_index a]
  have h := Flags.measured a v
  rw [edDegree_four] at h
  omega

namespace Series.Jet
open Gauge.Plane.Pole DiagPhase DiagPhase.FlowPole DiagonalLoss Triple.Census Triple.FourSplit
open EscapeCeil
variable {d : Idx 4 → ℂ} {V : ComplexMat 4}

/-- The regular locus can be counted without a finiteness hypothesis on the fiber. -/
theorem regular_exact (a : AlgebraicIndependent ℚ d) :
    Nat.card (Reg d) = 30976 ∧ Census32.U d = 8 ∧ Census32.V d = 27 ∧
      Census32.W d = 20 ∧ Census32.Z d = 314 := by
  have h := (regular_and_poles a).1
  rw [edDegree_four] at h
  have e := SymmetricCut.regular_census a
  unfold SymmetricCut.extra at e
  obtain ⟨_,_,_,_⟩ := PolynomialArc.packets a
  omega

theorem poles_exact (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) :
    Nat.card (Esc (ray d V)) = 416 ∧ Nat.card (Local d V) = 52 ∧
      Nat.card (Outside d V) = 0 := by
  obtain ⟨x,i,_,_⟩ := independent_on_open (P:=fun _ : SymmetricCut.Params => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  have e := SymmetricCut.budget i a h
  rw [SymmetricCut.joint_exact i] at e
  have k := local_lower a h
  rw [EscapeCeil.split a h]
  omega

theorem case_thirteen_of_finite (a : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    Thirteen d := (case_thirteen a f).mp generic_count_four

end Series.Jet

#print axioms marked_dimensions
#print axioms marked_initial
#print axioms marked_filtration
#print axioms SymmetricCut.joint_exact
#print axioms generic_count_four
#print axioms critical_count_four
#print axioms edDegree_four
#print axioms sp03_counterexample
#print axioms first_four
#print axioms rank_four_counterexample
#print axioms rank_four_centres_sum
#print axioms q_three
#print axioms equation_14_6
#print axioms index_difference
#print axioms Series.Jet.regular_exact
#print axioms Series.Jet.poles_exact
#print axioms Series.Jet.case_thirteen_of_finite
end SP03
end
