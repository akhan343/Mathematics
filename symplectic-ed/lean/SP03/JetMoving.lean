module
public import SP03.JetSpotFrame
public import SP03.JetActionMoving
public import SP03.JetFixed

/-! Sixteen escaping critical matrices and the remaining finite tests. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 3500000

open DiagPhase DiagPhase.FlowPole DiagonalLoss Triple.Census Triple.FourSplit
variable {d : Idx 4 → ℂ} {V : ComplexMat 4}

theorem moving (a : AlgebraicIndependent ℚ d) : MovingExample d := by
  obtain ⟨V,h⟩ := free_exists d
  obtain ⟨u,r⟩ := Set.nonempty_of_ncard_ne_zero
    ((simpleCut_two (h.clear a)).trans_ne (by decide))
  obtain ⟨L,R,P,q,f,s,hd,ht,k,l,b,t,y⟩ := JetSpot.prepared a h r
  exact JetFrame.moving_example a h r f s hd ht k l b t y

theorem all_sixteen (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (w : AlgBridge.Choices) :
    Hit (ray d V) (-1) (BoundaryRoute.candidate d V w) :=
  moving_all a h (moving a) w

theorem sixteen (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) :
    16 ≤ Nat.card (Esc (ray d V)) := by
  simpa [reward] using partial_poles a h {none} (by simpa [Example] using moving a)

theorem with_regular (a : AlgebraicIndependent ℚ d) :
    Nat.card (Reg d) + 16 ≤ edDegree 4 ∧ (Finite (Fiber d) → 16 ≤ loss d) := by
  obtain ⟨V,h⟩ := free_exists d
  obtain ⟨g⟩ := complex_model
  have j := independent_input g (mono_low 1 V) (by rw [part_mono]; exact h.joint a)
  have w := input_reduction d (mono_low 1 V) one_pos
  have s := sixteen a h
  refine ⟨(Nat.add_le_add_left s _).trans (regular_add_poles w j).2,fun f => ?_⟩
  rw [loss_eq_poles f w j]
  exact s

theorem rank_four : 30992 ≤ edDegree 4 := by
  obtain ⟨U,a,_⟩ := witnesses 4
  have v := a.comp (fun i : I => (i,i)) (by intro i j h; exact congrArg Prod.fst h)
  exact (Nat.add_le_add_right (PolynomialArc.regular_bound v) 16).trans (with_regular v).1

theorem odd_bound {w : Odd.Recursion.Weights 3} (a : AlgebraicIndependent ℚ w) :
    14408 ≤ Odd.Recursion.remainder w := by
  have g := Odd.Recursion.degree a
  rw [Triple.Triangle.ed_three,show 3+1=4 by decide] at g
  have t := rank_four
  omega

theorem six_lower (a : AlgebraicIndependent ℚ d) (l : ∀ i, Fixed d i) :
    31392 ≤ edDegree 4 ∧ (Finite (Fiber d) → 416 ≤ loss d) := by
  obtain ⟨V,h⟩ := free_exists d
  obtain ⟨g⟩ := complex_model
  have j := independent_input g (mono_low 1 V) (by rw [part_mono]; exact h.joint a)
  have w := input_reduction d (mono_low 1 V) one_pos
  have s := poles_from_examples a h (fun i => (l i).exampleOf a) (moving a) (swappable_exists a)
  refine ⟨(Nat.add_le_add (PolynomialArc.regular_bound a) s).trans
    (regular_add_poles w j).2,fun f => ?_⟩
  rw [loss_eq_poles f w j]
  exact s

theorem six_degree (a : AlgebraicIndependent ℚ d) (l : ∀ i, Fixed d i)
    (b : edDegree 4 ≤ 31393) :
    GenericCount 4 31392 ∧ (Finite (Fiber d) → Thirteen d) ∧
      ∀ {w : Odd.Recursion.Weights 3}, AlgebraicIndependent ℚ w → Odd.Recursion.remainder w=14608 := by
  obtain ⟨u,c⟩ := six_lower a l
  obtain ⟨n,y⟩ := degree_even (m:=4) (by decide)
  have g : GenericCount 4 31392 := generic_iff_degree.mpr (by omega)
  refine ⟨g,?_,fun {_} i => (Odd.Recursion.four i).mp g⟩
  intro f
  have k := c f
  have h := PolynomialArc.sector a f
  have m := Diagonal.degree_of_positive a ((Diagonal.finite_iff_positive a).mp f)
  exact ((PolynomialArc.complete_iff a).mpr ⟨by omega,by omega⟩).2

#print axioms moving
#print axioms all_sixteen
#print axioms sixteen
#print axioms with_regular
#print axioms rank_four
#print axioms odd_bound
#print axioms six_lower
#print axioms six_degree

end SP03.Series.Jet
end
