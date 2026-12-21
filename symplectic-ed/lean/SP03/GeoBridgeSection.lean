module
public import SP03.GeoBridgeJet

/-! The scheme-theoretic tangent of the moving logarithmic section over the dual numbers. Its image modulo frames and scaling has the same kernel as the fixed-tensor incidence. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags.Bridge
open Matrix Gauge
variable {m r : ℕ} {U Z W : ComplexMat m} {A B : Tall m r ℂ} {K : Sq r ℂ}

/-- The actual section over the dual numbers, evaluated on all moving
fundamental fields. Under the full-frame hypothesis these span. -/
def stationaryJet (U : ComplexMat m) (A B : Tall m r Jet) (K : Sq r Jet) :=
  Aᵀ * jet (std m ℂ) 0 * A=0 ∧ Bᵀ * jet (std m ℂ) 0 * B=0 ∧
    ∀ y : Dir m r, jetLog (jet U 0) (matrix A B K) (jetSpeed A B K y)=0

theorem zero_eval (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (n : matrix A B K≠0) (x y : Dir m r) :
    jetLog (jet U 0) (matrix (leftJet A x) (rightJet B x) (coreJet K x))
      (jetSpeed (leftJet A x) (rightJet B x) (coreJet K x) y) =
        pair 0 (quotientHess a p n (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)) := by
  rw [jet_log,(at_center p.centre a n _).mpr (p.zero y),← logHess_deriv p]
  rfl

theorem stationary_iff (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (n : matrix A B K≠0) (x : Dir m r) :
    stationaryJet U (leftJet A x) (rightJet B x) (coreJet K x) ↔
      Submodule.Quotient.mk x ∈ fiberTangent U A B K := by
  rw [← clean a p n,LinearMap.mem_ker,LinearMap.ext_iff,Submodule.Quotient.forall]
  constructor
  · intro t y
    have z := t.2.2 y
    rw [zero_eval a p n] at z
    exact congrArg TrivSqZeroExt.snd z
  intro u
  refine ⟨(jet_isotropic p.leftIso).mpr (acts x.1.property _),
    (jet_isotropic p.rightIso).mpr (acts x.2.1.property _),?_⟩
  intro y
  rw [zero_eval a p n,u y]
  rfl

theorem all_variations (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (n : matrix A B K≠0) (P Q : Tall m r ℂ) (C : Sq r ℂ) :
    stationaryJet U (jet A P) (jet B Q) (jet K C) ↔
      variation A P ∧ variation B Q ∧
      (∃ c : ℂ, matrix P B K + matrix A Q K + matrix A B C=c • matrix A B K) ∧
      Pᵀ*(U-matrix A B K)*B + Aᵀ*(U-matrix A B K)*Q=0 := by
  by_cases u : variation A P ∧ variation B Q
  · obtain ⟨x,rfl,rfl,rfl⟩ := (full_chart p.left p.right C).mp u
    change stationaryJet U (leftJet A x) (rightJet B x) (coreJet K x) ↔ _
    rw [stationary_iff a p n,← clean a p n,quotient_ker a p n,speed_expand,
      and_iff_right u.1,and_iff_right u.2]
    rfl
  refine iff_of_false (fun t => u ⟨(jet_isotropic p.leftIso).mp t.1,
      (jet_isotropic p.rightIso).mp t.2.1⟩) (fun t => u ⟨t.1,t.2.1⟩)

end SP03.Series.Flags.Bridge
end
