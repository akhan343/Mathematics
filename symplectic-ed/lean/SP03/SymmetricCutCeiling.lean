module
public import SP03.SymmetricCutMirror
public import SP03.JetEquation
public import SP03.EscapeCeil

/-! The first possible larger degree, and a comparison with the diagonal pole count. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
open PrimeFiber PrimeLift
set_option maxHeartbeats 2000000

open Module DiagPhase DiagPhase.FlowPole DiagonalLoss Triple.Census Triple.FourSplit
variable {x : Params} {d : I → ℂ} {V : M}

theorem eight_dvd : 8 ∣ edDegree 4 := by
  obtain ⟨x,a,_,_⟩ := independent_on_open (P:=fun _ : Params => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  rw [degree_eight a]
  exact dvd_add (by decide) (dvd_mul_right _ _)

theorem gap : edDegree 4 = 31392 ∨ 31400 ≤ edDegree 4 := by
  obtain ⟨k,h⟩ := eight_dvd
  have b := Jet.degree_lower
  omega

theorem exact_iff_ceiling : GenericCount 4 31392 ↔ edDegree 4 ≤ 31399 := by
  rw [generic_iff_degree]
  have b := gap
  omega

theorem lower (a : AlgebraicIndependent ℚ x) : 3652 ≤ finrank ℂ (joint x) := by
  have b := Jet.degree_lower
  rw [degree_eight a] at b
  omega

theorem exact_iff_joint (a : AlgebraicIndependent ℚ x) :
    GenericCount 4 31392 ↔ finrank ℂ (joint x) ≤ 3652 := by
  rw [exact_iff_ceiling,degree_eight a]
  omega

theorem equation_iff (a : AlgebraicIndependent ℚ (flat V)) (v : Flags.Choices V) :
    Merge.Integral v ↔ 4*Flags.fixedIndex v 3 - Flags.fixedIndex v 4 ≤ 8215 := by
  rw [Merge.Pack.integral_iff_degree a, exact_iff_ceiling,Flags.fixed_index a,Flags.fixed_index a]
  have h := Flags.measured a v
  omega

theorem excess (i : AlgebraicIndependent ℚ x) (a : AlgebraicIndependent ℚ d)
    (f : Finite (Fiber d)) (h : FreeRay d V) :
    8 * (finrank ℂ (joint x) - 3652) =
      32 * (finrank ℂ (mirrorMinus d) - 750) +
      8 * (Nat.card (EscapeCeil.Local d V) - 52) + Nat.card (EscapeCeil.Outside d V) := by
  have e := EscapeCeil.degree_residual a h f
  rw [degree_eight i] at e
  omega

theorem outside_dvd (a : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) (h : FreeRay d V) :
    8 ∣ Nat.card (EscapeCeil.Outside d V) := by
  obtain ⟨x,i,_,_⟩ := independent_on_open (P:=fun _ : Params => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  have e := excess i a f h
  omega

#print axioms eight_dvd
#print axioms exact_iff_ceiling
#print axioms exact_iff_joint
#print axioms equation_iff
#print axioms excess
#print axioms outside_dvd

end SP03.SymmetricCut
end
