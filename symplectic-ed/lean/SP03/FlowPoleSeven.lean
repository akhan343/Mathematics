module
public import SP03.FlowPoleConic
public import SP03.FlowArcTest

/-! Seven normalized polynomial tests for the interpolation arcs. The
six fixed types and the varying hyperplane section use the same standard
eigenconic. Instantiation at all prescribed transformed inputs is essential. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss AlgBridge Triple Triple.Census Triple.FourSplit
set_option maxHeartbeats 2400000
attribute [local instance 2000] HahnSeries.instAlgebra
variable {P : FlowPole.Data} {d : I → ℂ} {L : M} {k : ℕ}

def transformed (g : Mask) (o e : Bool) (P : FlowPole.Data) : FlowPole.Data :=
  let A := if o then Pᵀ else P
  let B := if e then A else mirror A
  Residual.constant (D g) * B * Residual.constant (D g)

theorem transformed_path (g : Mask) (o e : Bool) (P : FlowPole.Data) :
    path (transformed g o e P)=source g o e (path P) := by
  let f : Polynomial ℂ →+* F := (Polynomial.aeval parameter).toRingHom
  have k : f.mapMatrix (Residual.constant (D g)) = datum (D g) := by
    ext i j : 1
    change Polynomial.aeval parameter (Polynomial.C (D g i j)) = _
    rw [Polynomial.aeval_C]
    rfl
  change f.mapMatrix (transformed g o e P) = _
  cases e <;> cases o <;>
    simp only [transformed,ite_true,Bool.false_eq_true,ite_false,map_mul,k,mirror_map] <;> rfl

def ProjectiveCert (P : FlowPole.Data) (L : M) (k : ℕ) :=
  ∃ c : ℂ, c ≠ 0 ∧ Residual.Certified P (c • L) k

theorem ProjectiveCert.hit (t : ProjectiveCert P L k) :
    Hit (path P) (-(k:ℚ)/12) L := by
  obtain ⟨c,b,j⟩ := t
  obtain ⟨X,v,r,x⟩ := j.seed
  exact ⟨X,c,v,r,b,x⟩

theorem depthL_rate (i : Label) : -(depthL i:ℚ)/12 = rateL i := by
  rcases i with ⟨i,s⟩|⟨i|i,s,t⟩ <;> norm_num [depthL,rateL]

/-- No Hahn-series, fiber-cardinality, or power-series assumptions. -/
def SevenTests (d : I → ℂ) (P : FlowPole.Data) :=
  let V := PolynomialArc.coeff P 1
  Clear d V ∧
    (∀ (i : Kind) (g : Mask) (o e : Bool),
      ProjectiveCert (transformed g o e P) (standard d i) (depthL (rep i))) ∧
    ∀ (o e t : Bool) (u : ℂ), SimpleCut d (velocity (normalMask t) o e V) u →
      ProjectiveCert (transformed (normalMask t) o e P) (chart d Complex.I 1 u) 12

theorem SevenTests.seeds (a : AlgebraicIndependent ℚ d) (h : SevenTests d P) :
    FixedSeeds d (path P) := by
  obtain ⟨v,x,y⟩ := h
  refine six_seeds a ?_ (moving_of_one a v ?_)
  · intro i g o e
    have k := (x i g o e).hit
    rwa [transformed_path,depthL_rate] at k
  intro o e t u b
  have k := (y o e t u b).hit
  rwa [transformed_path,show -((12:ℕ):ℚ)/12= -1 by norm_num] at k

theorem seven_through (a : AlgebraicIndependent ℚ d)
    (h : PolynomialArc.Check d (SevenTests d)) :
    ∀ x : Fiber d, Through d x.val :=
  PolynomialArc.through a h fun _ _ i r v => fixed_count a i r (v.seeds a)

end SP03.Series.DiagPhase.FlowPole
end
