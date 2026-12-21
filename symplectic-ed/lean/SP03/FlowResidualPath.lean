module
public import SP03.FlowResidualStable
public import SP03.FlowModuli

/-! A common polynomial input with no imposed endpoint or velocity. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.Residual
open Matrix DiagonalLoss PrimeLift FlowPole
set_option maxHeartbeats 2500000

open Polynomial Triple.Census Gauge.Plane.Pole Triple.FourSplit
attribute [local instance 2000] HahnSeries.instAlgebra
variable {P : FlowPole.Data} {d : I → ℂ}

/-- Only separation within each rate is needed. No prescribed catalogue
of lines and no restrictions on the linear term are required. -/
def Candidates (P : FlowPole.Data) :=
  ∃ L : Slot → M, (∀ i, L i ≠ 0) ∧
    (∀ i j, rate i = rate j → AlgBridge.line (L i) = AlgBridge.line (L j) → i=j) ∧
    ∀ i, CoeffTest P (L i) (depth i)

theorem Candidates.count {g : F ≃+* ℂ}
    (h : AlgebraicIndependent ℚ (flat (g.mapMatrix (FlowPole.path P))))
    (r : rot (FlowPole.path P) = FlowPole.path P) (c : Candidates P) :
    416 ≤ Nat.card (Esc (FlowPole.path P)) := by
  obtain ⟨L,z,s,a⟩ := c
  refine phase_count h L z s ?_
  intro i j
  obtain ⟨Y,u,l,e⟩ := (a i).seed
  rw [rate_eq] at l e
  refine ⟨rot^[j.val] Y,?_,low_iff.mpr (fun q b => ?_),?_⟩
  · have k := turn_solution u j.val
    rw [Function.iterate_fixed r] at k
    exact k
  · rw [iter,low_iff.mp l q b,smul_zero]
  rw [iter,e]

theorem Candidates.move (c : Candidates P) (V : M) :
    ∃ Q : FlowPole.Data, Q.map (eval (0:ℂ)) = P.map (eval (0:ℂ)) ∧
      PolynomialArc.endpoint Q = V ∧ Candidates Q := by
  obtain ⟨L,z₀,s,a⟩ := c
  choose N b using fun i => (a i).stable
  let n := Finset.univ.sup N + 1
  let W := V - PolynomialArc.endpoint P
  refine ⟨changeEnd P n W,?_,?_,L,z₀,s,fun i => b i n ?_ W⟩
  · ext i j
    change eval (0:ℂ) (P i j + X^n * C (W i j)) = eval (0:ℂ) (P i j)
    simp [n]
  · ext i j
    change eval (1:ℂ) (P i j + X^n * C (V i j - eval (1:ℂ) (P i j))) = V i j
    simp
  exact Nat.le_succ_of_le (Finset.le_sup (f:=N) (Finset.mem_univ i))

theorem single (a : AlgebraicIndependent ℚ d)
    (h : P.map (eval (0:ℂ)) = diagonal d) (c : Candidates P) :
    31392 ≤ edDegree 4 ∧ (Finite (Fiber d) → 416 ≤ loss d) := by
  obtain ⟨V,v,_⟩ := witnesses 4
  obtain ⟨Q,q,e,t⟩ := c.move V
  let b := Finset.univ.sup (fun i : Entry 4 => (Q i.1 i.2).natDegree)
  have y : PolynomialArc.Ends b (FlowPole.path Q) (PolynomialArc.endpoint Q) :=
    fun i j => ⟨Q i j,Finset.le_sup (f:=fun x : Entry 4 => (Q x.1 x.2).natDegree)
      (Finset.mem_univ (i,j)),rfl,rfl⟩
  rw [e] at y
  obtain ⟨g⟩ := complex_model
  have j := y.independent v g
  have u := t.count j y.fixed
  have w : over (diagonal d) (FlowPole.path Q) := by
    rw [← h,← q]
    exact over_formal (m:=4) (fun i => Q i.1 i.2)
  constructor
  · exact (Nat.add_le_add (PolynomialArc.regular_bound a) u).trans (regular_add_poles w j).2
  intro f
  rw [loss_eq_poles f w j]
  exact u

theorem single_complete (a : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    (h : P.map (eval (0:ℂ)) = diagonal d) (c : Candidates P) (b : edDegree 4 ≤ 31393) :
    GenericCount 4 31392 ∧ Thirteen d := by
  apply (PolynomialArc.complete_iff a).mpr
  obtain ⟨_,_,_,_,_,_,_,r,_,k⟩ := PolynomialArc.window a f b
  have t := (single a h c).2 f
  have j := Diagonal.degree_of_positive a ((Diagonal.finite_iff_positive a).mp f)
  constructor <;> omega

#print axioms single
#print axioms single_complete

end SP03.Series.DiagPhase.Residual
end
