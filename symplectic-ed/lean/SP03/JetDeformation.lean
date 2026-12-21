module
public import SP03.JetFreeCurve
public import SP03.JetCount

/-! Rank-four escape counts for arbitrary higher terms and a criterion using the two residual cardinalities. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix
set_option maxHeartbeats 3500000

open DiagPhase DiagPhase.FlowPole DiagonalLoss Gauge.Plane.Pole Triple.Census Triple.FourSplit
variable {d : Idx 4 → ℂ} {Y : Mat 4 F} {p : ℚ}

theorem escape_lower (hp : 0 < p) (j : low p Y)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y)))) :
    416 ≤ Nat.card (Esc (BoundaryRoute.input d Y)) := by
  have a : AlgebraicIndependent ℚ d := h.comp Sum.inl Sum.inl_injective
  obtain ⟨V,k,t⟩ := all_poles a
  rwa [first_escape hp j h (k.joint a)]

theorem budget (hp : 0 < p) (j : low p Y)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y)))) :
    let U := BoundaryRoute.input d Y
    Nat.card (Reg d) ≤ Nat.card (Bdd U) ∧ 30976 ≤ Nat.card (Bdd U) ∧
    416 ≤ Nat.card (Esc U) ∧
    edDegree 4 = 31392 + (Nat.card (Bdd U) - 30976) + (Nat.card (Esc U) - 416) ∧
    (GenericCount 4 31392 ↔ Nat.card (Reg d) = 30976 ∧
      Nat.card (Bdd U) = 30976 ∧ Nat.card (Esc U) = 416) := by
  classical
  have a : AlgebraicIndependent ℚ d := h.comp Sum.inl Sum.inl_injective
  have x := PolynomialArc.regular_bound a
  have z := escape_lower hp j h
  obtain ⟨g⟩ := complex_model
  have k := independent_input g j h
  obtain ⟨e⟩ := independent_equiv k
  let := Finite.of_equiv _ e.symm
  let U := BoundaryRoute.input d Y
  have l := Nat.card_congr ((Equiv.sumCompl (fun Z : DiagonalLoss.Solutions U => low 0 Z.val)).trans e)
  rw [Nat.card_sum,Nat.card_fin] at l
  change Nat.card (Bdd U) + Nat.card (Esc U) = edDegree 4 at l
  have t : Nat.card (Reg d) + Nat.card (Esc U) ≤ edDegree 4 :=
    (regular_add_poles (input_reduction d j hp) k).2
  change 416 ≤ Nat.card (Esc U) at z
  dsimp only [U] at l t z
  dsimp only
  rw [generic_iff_degree]
  refine ⟨by omega,by omega,z,by omega,?_⟩
  constructor
  · intro b
    exact ⟨by omega,by omega,by omega⟩
  rintro ⟨_,b,c⟩
  omega

#print axioms escape_lower
#print axioms budget

end SP03.Series.Jet
end
