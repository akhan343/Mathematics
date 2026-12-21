module
public import SP03.FlowArcPath
public import SP03.FlowResidualLift

/-! Only finite polynomial identities are needed for pole existence on the interpolation curves. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.PolynomialArc
open Matrix Gauge.Plane.Pole AlgBridge DiagonalLoss Triple.Census Triple.FourSplit
set_option maxHeartbeats 2500000

attribute [local instance 2000] HahnSeries.instAlgebra
open Polynomial
variable {V E X : M} {U : HF} {P : FlowPole.Data} {d : I → ℂ}

def coeff (P : FlowPole.Data) (n : ℕ) : M := P.map (fun p => p.coeff n)
def endpoint (P : FlowPole.Data) : M := P.map (fun p => p.eval 1)

theorem hahn_coeff (p : Polynomial ℂ) (n : ℕ) :
    (aeval parameter p).coeff (n : ℚ) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q h k => rw [map_add,HahnSeries.coeff_add,h,k,coeff_add]
  | monomial i x =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C,C_mul_X_pow_eq_monomial,
        coeff_monomial]
    change (HahnSeries.single 0 x * HahnSeries.single (1:ℚ) (1:ℂ)^i).coeff (n:ℚ) = _
    rw [HahnSeries.single_pow,HahnSeries.single_mul_single,one_pow,mul_one,nsmul_eq_mul,
        mul_one,zero_add]
    by_cases h : i=n
    · subst i; simp
    have v : (n:ℚ) ≠ i := by exact_mod_cast (Ne.symm h)
    rw [HahnSeries.coeff_single_of_ne v]; simp [h]

theorem first_terms {A : M} (h : Jet (FlowPole.path P) A E) :
    coeff P 0 = A ∧ coeff P 1 = E := by
  have e (n : ℕ) : part n (FlowPole.path P) = coeff P n :=
    Matrix.ext fun i j => hahn_coeff (P i j) n
  have f := e 0
  have g := e 1
  rw [Nat.cast_zero,h.now.2] at f
  rw [Nat.cast_one] at g
  have a : part 1 (datum A)=0 := by
    ext i j
    exact HahnSeries.coeff_single_of_ne one_ne_zero
  have b := h.slope
  rw [part_sub,a,sub_zero,g] at b
  exact ⟨f.symm,b⟩

/-- A proof may mix the bivariate and residual tests across the 160 slots. -/
def Tests (d : I → ℂ) (P : FlowPole.Data) :=
  ∃ L : Slot → M, (∀ i, L i ≠ 0) ∧
    (∀ i, AlgBridge.line (L (.inl i)) = AlgBridge.line (lead d i)) ∧
    Function.Injective (fun j => AlgBridge.line (L (.inr j))) ∧
    ∀ i, Residual.Certified P (L i) (FlowPole.depth i)

theorem Tests.seeds (t : Tests d P) : FlowPole.FixedSeeds d (FlowPole.path P) := by
  obtain ⟨L,z,f,m,c⟩ := t
  have v (i : Slot) :
      ∃ X : HF, critical (FlowPole.path P) X ∧ low (rate i) X ∧ part (rate i) X=L i := by
    rw [← FlowPole.rate_eq i]
    exact (c i).seed
  choose Y k l y using v
  have r (i : Slot) : initial Y i = AlgBridge.line (L i) := by rw [initial,y]
  exact ⟨Y,k,l,fun i => by rw [y]; exact z i,fun i => (r _).trans (f i),
    fun i j e => m ((r _).symm.trans (e.trans (r _)))⟩

theorem at_target (v : AlgebraicIndependent ℚ (flat V)) :
    ∃ W, critical V W := by
  obtain ⟨e⟩ := independent_count v
  let W := e.symm ⟨0,(degree_bounds 4).1⟩
  exact ⟨W.val,W.property⟩

/-- A single end datum is used for all the arcs. -/
def Check (d : I → ℂ) (test : FlowPole.Data → Prop) :=
  ∃ (n : ℕ) (B : Fin n → M) (V : M), (∀ i, AlgBridge.Sector d (B i)) ∧
    AlgebraicIndependent ℚ (flat V) ∧
    ∀ P : FlowPole.Data, (∀ i j, (P i j).natDegree ≤ 66) → endpoint P = V →
      coeff P 0 = diagonal d → GoodVelocity d B (coeff P 1) → test P

theorem through {test : FlowPole.Data → Prop} (a : AlgebraicIndependent ℚ d)
    (h : Check d test) (pole : ∀ (P : FlowPole.Data) (g : F ≃+* ℂ),
      AlgebraicIndependent ℚ (flat (g.mapMatrix (FlowPole.path P))) →
      rot (FlowPole.path P) = FlowPole.path P → test P →
      416 ≤ Nat.card (Esc (FlowPole.path P))) :
    ∀ x : Fiber d, Through d x.val := by
  obtain ⟨n,B,V,b,v,k⟩ := h
  obtain ⟨W,w⟩ := at_target v
  obtain ⟨g⟩ := complex_model
  intro x
  obtain ⟨E,L,U,Y,u,c,r,y,e,_⟩ := transverse a x.property B b w
  have j := e.independent v g
  have fixed := e.fixed
  choose p t z o using e
  let P : FlowPole.Data := of p
  have f : FlowPole.path P=U := Matrix.ext z
  subst U
  obtain ⟨r₀,r₁⟩ := first_terms r
  exact ⟨g,FlowPole.path P,⟨⟨Y,c⟩,y.now.1⟩,r.now,j,y.now.2,pole P g j fixed
    (k P t (Matrix.ext o) r₀ (by rwa [r₁]))⟩

theorem test_through (a : AlgebraicIndependent ℚ d) (h : Check d (Tests d)) :
    ∀ x : Fiber d, Through d x.val :=
  through a h fun _ _ i r v => FlowPole.fixed_count a i r v.seeds

end SP03.Series.DiagPhase.PolynomialArc
end
