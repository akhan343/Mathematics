module
public import SP03.ConeBalance
public import SP03.PolarTest

/-! A purely projective sufficient condition for the deformation through every affine point.
No comparison of scheme lengths in the special fiber is assumed. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation
open Matrix Gauge.Plane.Pole DiagPhase DiagonalLoss
set_option maxHeartbeats 3000000

variable {d : Idx 4 → ℂ} {X E V L : M} {U Z : HF} {r t q : ℚ} {δ : Derv}


def ChartTest (d : I → ℂ) :=
  ∀ W, Direction d W →
    AlgBridge.Sector d W ∨ (Polar.Chart.Clean W ∧ Polar.Chart.Clean Wᵀ)

theorem polar_test (a : AlgebraicIndependent ℚ d) (h : ChartTest d) : ConicPoles d := by
  intro U Z q b c k l w
  obtain ⟨f⟩ := complex_model
  have g := critical_zero_diagonal a ((transport f _ _).mp c) l k.ne b
  have t := Ray.first_orth c b.1 l
  have u := Ray.first_orth (transpose_branch c) b.1.tr l.tr
  rw [b.2] at t
  rw [part_transpose,part_transpose,b.2,diagonal_transpose] at u
  have z := Ray.first_central c b.1 l k k
  rcases h _ ⟨w,z,t,u,g,zero_mate a t u,two_rows a t u g w⟩ with m|⟨y,v⟩
  · exact m
  obtain ⟨r,e,s⟩ := Polar.Chart.regular y v z
  exact False.elim (w (Polar.excluded (Polar.diagonal_gram a) b.2
    (Polar.of_critical c b.1) l rfl k r e s))

theorem chart_case (a : AlgebraicIndependent ℚ d) (h : ChartTest d) :
    (GenericCount 4 31392 ↔ Thirteen d) ∧
    (∀ {X : M}, critical (diagonal d) X → Through d X) ∧
    (∀ {X : M}, critical (diagonal d) X → ¬Matching.Good d X → 31394 ≤ edDegree 4) := by
  have p : ConicPoles d := polar_test a h
  exact ⟨Jet.exact_iff_ceiling.trans (thirteen_iff a p).symm, fun {_} c => through_every a p c,
    fun {_} c s => singular_gap a p c s⟩

theorem chart_equation {A : ComplexMat 4} (a : AlgebraicIndependent ℚ d) (h : ChartTest d)
    (u : AlgebraicIndependent ℚ (flat A)) (v : Flags.Choices A) :
    Merge.Integral v ↔ Thirteen d :=
  (Merge.Pack.integral_iff_degree u v).trans (chart_case a h).1

#print axioms polar_test
#print axioms chart_case
#print axioms chart_equation

end SP03.Series.PoleVariation
end
