module
public import SP03.FlowRayAux
public import SP03.FlowResidualPath

/-! Seven individual examples on free rays suffice for the lower bound, with no common velocity required. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss BoundaryRoute Gauge.Plane.Pole
set_option maxHeartbeats 2500000
variable {d : I → ℂ} {V : M}

open Triple.Census Triple.FourSplit
attribute [local instance 2000] HahnSeries.instAlgebra

def pencil (d : I → ℂ) (V : M) : FlowPole.Data :=
  of fun i j => Polynomial.C (diagonal d i j) + Polynomial.X * Polynomial.C (V i j)

theorem path_pencil (d : I → ℂ) (V : M) : path (pencil d V) = ray d V := by
  rw [ray_eq]
  ext i j : 1
  change Polynomial.aeval parameter
    (Polynomial.C (diagonal d i j) + Polynomial.X * Polynomial.C (V i j)) = _
  rw [map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_C,Polynomial.aeval_X]
  rfl

def FixedTest (d : I → ℂ) (i : Kind) :=
  ∃ V, FreeRay d V ∧ ProjectiveCert (pencil d V) (standard d i) (depthL (rep i))

def MovingTest (d : I → ℂ) :=
  ∃ V u, FreeRay d V ∧ SimpleCut d V u ∧
    ProjectiveCert (pencil d V) (AlgBridge.chart d Complex.I 1 u) 12

def SevenExamples (d : I → ℂ) := (∀ i, FixedTest d i) ∧ MovingTest d

theorem FixedTest.exampleOf {i : Kind} (h : FixedTest d i) : FixedExample d i := by
  obtain ⟨V,w,v⟩ := h
  have u := v.hit
  rw [path_pencil,depthL_rate] at u
  exact ⟨V,w,u⟩

theorem MovingTest.exampleOf (h : MovingTest d) : MovingExample d := by
  obtain ⟨V,u,w,t,v⟩ := h
  have b := v.hit
  rw [path_pencil,show -((12:ℕ):ℚ)/12= -1 by norm_num] at b
  exact ⟨V,u,w,t,b⟩

theorem seven_rays (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (z : SevenExamples d) : 416 ≤ Nat.card (Esc (ray d V)) :=
  poles_from_examples a h (fun i => (z.1 i).exampleOf) z.2.exampleOf (swappable_exists a)

theorem seven_lower (a : AlgebraicIndependent ℚ d) (z : SevenExamples d) :
    31392 ≤ edDegree 4 ∧ (Finite (Fiber d) → 416 ≤ loss d) := by
  obtain ⟨V,h⟩ := free_exists d
  obtain ⟨g⟩ := complex_model
  have j := independent_input g (mono_low 1 V) (by rw [part_mono]; exact h.joint a)
  have u := seven_rays a h z
  have w := input_reduction d (mono_low 1 V) one_pos
  constructor
  · exact (Nat.add_le_add (PolynomialArc.regular_bound a) u).trans (regular_add_poles w j).2
  intro f
  rw [loss_eq_poles f w j]
  exact u

theorem seven_degree (a : AlgebraicIndependent ℚ d) (z : SevenExamples d)
    (b : edDegree 4 ≤ 31393) :
    GenericCount 4 31392 ∧ (Finite (Fiber d) → Thirteen d) ∧
      ∀ {w : Odd.Recursion.Weights 3}, AlgebraicIndependent ℚ w → Odd.Recursion.remainder w=14608 := by
  obtain ⟨l,c⟩ := seven_lower a z
  obtain ⟨n,y⟩ := degree_even (m:=4) (by decide)
  have g : GenericCount 4 31392 := generic_iff_degree.mpr (by omega)
  refine ⟨g,?_,fun {_} i => (Odd.Recursion.four i).mp g⟩
  intro f
  have k := c f
  have h := PolynomialArc.sector a f
  have m := Diagonal.degree_of_positive a ((Diagonal.finite_iff_positive a).mp f)
  exact ((PolynomialArc.complete_iff a).mpr ⟨by omega,by omega⟩).2

#print axioms seven_rays
#print axioms seven_lower
#print axioms seven_degree

end SP03.Series.DiagPhase.FlowPole
end
