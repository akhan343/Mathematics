module
public import SP03.SymmetricCutThirtyTwo
public import SP03.ProjectiveCeil
public import SP03.AffineCeil

/-! Quantifying each possible source of an excess, and combining the independent upper tests. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
open PrimeFiber PrimeLift
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

open Module DiagPhase DiagPhase.FlowPole DiagonalLoss Triple.Census Triple.FourSplit
open EscapeCeil EscapeCeil.Grid
variable {x : Params} {d : I → ℂ} {V : M}

def extra (d : I → ℂ) :=
  16*(Census32.U d - 8) + 8*(Census32.V d - 27) + 4*(Census32.W d - 20) +
    (Census32.Z d - 314)

theorem regular_census (a : AlgebraicIndependent ℚ d) :
    Nat.card (Reg d) = 30976 + 32 * extra d := by
  obtain ⟨_,_,_,_⟩ := PolynomialArc.packets a
  rw [Census32.census a,extra]
  omega

/-- The total contribution can be bounded before assuming diagonal finiteness. -/
theorem budget (i : AlgebraicIndependent ℚ x) (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) :
    4 * extra d + (Nat.card (Local d V) - 52) + (Nat.card (Outside d V) + 7) / 8 ≤
    finrank ℂ (joint x) - 3652 := by
  obtain ⟨g⟩ := complex_model
  have k := independent_input g (mono_low 1 V) (by rw [part_mono]; exact h.joint a)
  have w := (regular_add_poles (input_reduction d (mono_low 1 V) one_pos) k).2
  change Nat.card (Reg d) + Nat.card (Esc (ray d V)) ≤ edDegree 4 at w
  rw [regular_census a,EscapeCeil.split a h,degree_eight i] at w
  have l := local_lower a h
  omega

theorem budget_exact (i : AlgebraicIndependent ℚ x) (a : AlgebraicIndependent ℚ d)
    (f : Finite (Fiber d)) (h : FreeRay d V) :
    finrank ℂ (joint x) - 3652 = 4 * (extra d + Diagonal.defect d) +
      (Nat.card (Local d V) - 52) + Nat.card (Outside d V) / 8 := by
  have e := excess i a f h
  rw [Diagonal.character_count a f,Census32.units] at e
  obtain ⟨_,_,_,_⟩ := PolynomialArc.packets a
  unfold extra
  omega

theorem singular_gap (a : AlgebraicIndependent ℚ d) (p : PoleVariation.ConicPoles d)
    {X : M} (c : critical (diagonal d) X) (s : ¬Matching.Good d X) :
    31400 ≤ edDegree 4 := by
  have w := PoleVariation.singular_gap a p c s
  have g := gap
  omega

/-- If the current three upper tests of the regular census are discharged, only Z
remains in that census. The defect term is separate and measures singular length. -/
theorem last_packet (a : AlgebraicIndependent ℚ d) {S : AffineCeil.Rows}
    (r : AffineCeil.Test d S) (v : Census32.V d ≤ 27) (w : Census32.W d ≤ 20) :
    extra d = Census32.Z d - 314 := by
  rw [extra,AffineCeil.exact_U a r]
  omega

theorem tests {ρ τ : Type} [Fintype ρ] [Fintype τ] (a : AlgebraicIndependent ℚ d)
    (h : FreeRay d V) (t : ProjectiveCeil.Graded d ρ τ) {S : AffineCeil.Rows}
    (r : AffineCeil.Test d S) (v : Census32.V d ≤ 27) (w : Census32.W d ≤ 20)
    {φ : DataField 4 →+* F} (b : OnRay d V φ) :
    GenericCount 4 31392 ↔ Finite (Fiber d) ∧ IsReduced (Triple.FourSplit.A d) ∧
      Census32.Z d ≤ 314 ∧ Classification d V (cost (distance φ)) ∧ Bounds d V := by
  have p : PoleVariation.ConicPoles d := t.conic a
  have j (f : Finite (Fiber d)) : finrank ℂ (mirrorMinus d) ≤ 750 ↔
      IsReduced (Triple.FourSplit.A d) ∧ Census32.Z d ≤ 314 := by
    have u := last_packet a r v w
    obtain ⟨_,_,_,_⟩ := PolynomialArc.packets a
    rw [Diagonal.character_count a f,Census32.units,← Diagonal.reduced_iff a f]
    unfold extra at u
    omega
  constructor
  · intro g
    have f := ((PoleVariation.chart_case a t.chart).1.mp g).1
    obtain ⟨x,⟨c,y⟩,_⟩ := (degree_iff_tests a h f b).mp g
    exact ⟨f,((j f).mp x).1,((j f).mp x).2,c,y⟩
  rintro ⟨f,z,k,c,y⟩
  exact from_tests a h f ((j f).mpr ⟨z,k⟩) p b c y

#print axioms budget
#print axioms budget_exact
#print axioms singular_gap
#print axioms tests

end SP03.SymmetricCut
end
