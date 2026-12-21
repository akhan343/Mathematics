module
public import SP03.JetTraceHit
public import SP03.JetCombined

/-! All four contributions to the specialization loss on one free ray. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 3500000

open DiagPhase DiagPhase.FlowPole DiagonalLoss Triple.Census Triple.FourSplit
variable {d : Idx 4 → ℂ}

theorem all_poles (a : AlgebraicIndependent ℚ d) :
    ∃ V : ComplexMat 4, FreeRay d V ∧ 416 ≤ Nat.card (Esc (ray d V)) := by
  obtain ⟨u,i,l⟩ := JetSpot.eight a
  obtain ⟨v,j,m⟩ := JetSpot.Trace.four a
  let W : Half.Index 8 ⊕ Half.Index 4 → ComplexMat 4 :=
    Sum.elim (Half.lineAt d u) (Half.lineAt d v)
  have nz (x) : W x ≠ 0 := by
    rcases x with x|x
    · exact Half.nonzero a 0 u (.inl x)
    exact Half.nonzero a 0 v (.inl x)
  obtain ⟨V,h,n⟩ := free_avoid d W nz
  have l' : ∀ x, Hit (ray d V) (-1/2) (Half.lineAt d u x) :=
    Half.transported a h (fun o e t r => n (.inl (o,e,t,r))) fun r _ b y => (l r).hit a b y
  have m' : ∀ x, Hit (ray d V) (-3/4) (Half.lineAt d v x) :=
    Combined.transported a h (fun o e t r => n (.inr (o,e,t,r))) fun r _ b y => (m r).hit a b y
  exact ⟨V,h,Combined.count a h i j l' m'⟩

theorem regular_and_poles (a : AlgebraicIndependent ℚ d) :
    Nat.card (Reg d) + 416 ≤ edDegree 4 ∧ (Finite (Fiber d) → 416 ≤ loss d) := by
  obtain ⟨V,h,s⟩ := all_poles a
  obtain ⟨g⟩ := complex_model
  have j := independent_input g (mono_low 1 V) (by rw [part_mono]; exact h.joint a)
  have w := input_reduction d (mono_low 1 V) one_pos
  refine ⟨(Nat.add_le_add_left s _).trans (regular_add_poles w j).2,fun f => ?_⟩
  rw [loss_eq_poles f w j]
  exact s

theorem degree_lower : 31392 ≤ edDegree 4 := by
  obtain ⟨U,a,_⟩ := witnesses 4
  have v := a.comp (fun i : I => (i,i)) (by intro i j h; exact congrArg Prod.fst h)
  exact (Nat.add_le_add_right (PolynomialArc.regular_bound v) 416).trans (regular_and_poles v).1

theorem odd_lower {w : Odd.Recursion.Weights 3} (a : AlgebraicIndependent ℚ w) :
    14608 ≤ Odd.Recursion.remainder w := by
  have g := Odd.Recursion.degree a
  rw [Triple.Triangle.ed_three,show 3+1=4 by decide] at g
  have t := degree_lower
  omega

open Module

theorem case_index (a : AlgebraicIndependent ℚ d) {k : ℕ}
    (l : loss d = 32*k) (h : finrank ℂ (mirrorMinus d) + k = 763) : k = 13 := by
  have b := PolynomialArc.at_most_thirteen a l h
  have f := (Diagonal.finite_iff_positive a).mpr (by omega)
  have j := (regular_and_poles a).2 f
  omega

theorem case_thirteen (a : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    GenericCount 4 31392 ↔ Thirteen d := by
  constructor
  · intro g
    obtain ⟨k,_,_,x,y⟩ := (cases_marked a f).mp g
    have z := case_index a y x
    exact ((PolynomialArc.complete_iff a).mpr ⟨by omega,by omega⟩).2
  intro t
  exact ((PolynomialArc.complete_iff a).mpr ⟨t.2.2.2.2.1,t.2.2.2.2.2.1⟩).1

theorem sector_lower (a : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    7392 + 32 * finrank ℂ (mirrorMinus d) ≤ edDegree 4 ∧
    31392 + 32 * Diagonal.defect d ≤ edDegree 4 := by
  have w := Diagonal.degree_of_positive a ((Diagonal.finite_iff_positive a).mp f)
  have v := PolynomialArc.sector a f
  have j := (regular_and_poles a).2 f
  constructor <;> omega

#print axioms all_poles
#print axioms regular_and_poles
#print axioms degree_lower
#print axioms odd_lower
#print axioms case_index
#print axioms case_thirteen
#print axioms sector_lower

end SP03.Series.Jet
end
