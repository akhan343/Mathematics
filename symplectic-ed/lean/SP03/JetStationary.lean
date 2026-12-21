module
public import SP03.JetSpotOrdinary
public import SP03.JetHalfFree
public import SP03.JetHalfCount

/-! Sixteen moving and 128 half-order solutions on a common free ray. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 3500000

open DiagPhase DiagPhase.FlowPole DiagonalLoss Triple.Census Triple.FourSplit
variable {d : Idx 4 → ℂ}

theorem stationary (a : AlgebraicIndependent ℚ d) :
    ∃ (V : ComplexMat 4) (u : Fin 8 → ℂ), FreeRay d V ∧ Function.Injective u ∧
      ∀ j, Hit (ray d V) (-1/2) (Half.lineAt d u j) := by
  obtain ⟨u,i,t⟩ := JetSpot.eight a
  obtain ⟨V,h,b⟩ := half_free a u
  exact ⟨V,u,h,i,Half.transported a h b fun j _ k e => (t j).hit a k e⟩

theorem stationary_poles (a : AlgebraicIndependent ℚ d) :
    ∃ V : ComplexMat 4, FreeRay d V ∧ 144 ≤ Nat.card (Esc (ray d V)) := by
  obtain ⟨V,u,h,i,b⟩ := stationary a
  exact ⟨V,h,Half.count a h i b⟩

theorem regular_stationary (a : AlgebraicIndependent ℚ d) :
    Nat.card (Reg d) + 144 ≤ edDegree 4 ∧ (Finite (Fiber d) → 144 ≤ loss d) := by
  obtain ⟨V,h,s⟩ := stationary_poles a
  obtain ⟨g⟩ := complex_model
  have j := independent_input g (mono_low 1 V) (by rw [part_mono]; exact h.joint a)
  have w := input_reduction d (mono_low 1 V) one_pos
  refine ⟨(Nat.add_le_add_left s _).trans (regular_add_poles w j).2,fun f => ?_⟩
  rw [loss_eq_poles f w j]
  exact s

theorem degree_stationary : 31120 ≤ edDegree 4 := by
  obtain ⟨U,a,_⟩ := witnesses 4
  have v := a.comp (fun i : I => (i,i)) (by intro i j h; exact congrArg Prod.fst h)
  exact (Nat.add_le_add_right (PolynomialArc.regular_bound v) 144).trans (regular_stationary v).1

theorem odd_stationary {w : Odd.Recursion.Weights 3} (a : AlgebraicIndependent ℚ w) :
    14472 ≤ Odd.Recursion.remainder w := by
  have g := Odd.Recursion.degree a
  rw [Triple.Triangle.ed_three,show 3+1=4 by decide] at g
  have t := degree_stationary
  omega

theorem sector_stationary (a : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    7120 + 32 * Module.finrank ℂ (mirrorMinus d) ≤ edDegree 4 ∧
    (GenericCount 4 31392 → 5 ≤ loss d / 32 ∧ Module.finrank ℂ (mirrorMinus d) ≤ 758) := by
  have k := (regular_stationary a).2 f
  have g := Diagonal.degree_of_positive a ((Diagonal.finite_iff_positive a).mp f)
  rw [generic_iff_degree]
  constructor
  · omega
  intro l
  constructor <;> omega

#print axioms stationary
#print axioms stationary_poles
#print axioms regular_stationary
#print axioms degree_stationary
#print axioms odd_stationary
#print axioms sector_stationary

end SP03.Series.Jet
end
