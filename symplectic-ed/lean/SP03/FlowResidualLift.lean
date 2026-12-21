module
public import SP03.FlowResidualChart
public import SP03.FlowPoleBinary

/-! A univariate jet criterion at a possibly singular principal coefficient. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.Residual
open Matrix DiagonalLoss PrimeLift FlowPole
set_option maxHeartbeats 2500000

attribute [local instance 2000] HahnSeries.instAlgebra
abbrev Ring := Polynomial ℂ
def z : Ring := Polynomial.X
def ramify (P : FlowPole.Data) : FlowPole.Data :=
  (Polynomial.aeval (z^12) : Ring →ₐ[ℂ] Ring).toRingHom.mapMatrix P
def constant (L : M) : FlowPole.Data := (Polynomial.C : ℂ →+* Ring).mapMatrix L
def incl : Ring →+* Poly := (Polynomial.aeval s).toRingHom

theorem incl_z : incl z = s := Polynomial.aeval_X s

theorem incl_constant (L : M) : incl.mapMatrix (constant L) = put L := by
  ext i j : 1
  change Polynomial.aeval s (Polynomial.C (L i j)) = _
  rw [Polynomial.aeval_C]
  rfl

theorem substitute (Y : HF) (p : Ring) :
    plug 0 Y (incl (Polynomial.aeval (z^12) p)) = Polynomial.aeval parameter p := by
  have c (x : ℂ) : plug 0 Y (incl (Polynomial.C x)) = HahnSeries.C x := by
    change plug 0 Y (Polynomial.aeval s (Polynomial.C x)) = _
    rw [Polynomial.aeval_C]
    exact MvPolynomial.eval₂Hom_C _ _ _
  induction p using Polynomial.induction_on' with
  | add p q a b => rw [map_add,map_add,map_add,a,b,map_add]
  | monomial n x =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_X,
      Polynomial.aeval_C,map_mul,map_pow,map_pow,incl_z,map_mul,map_pow,map_pow,plug_s,
      root_pow,show ((12:ℕ):ℚ)/12=1 by norm_num,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
    rw [show algebraMap ℂ Ring x=Polynomial.C x from rfl,c]
    rfl

theorem plug_parameter (P : FlowPole.Data) (Y : HF) :
    (plug 0 Y).mapMatrix (incl.mapMatrix (ramify P)) = path P := by
  ext i j : 1
  exact substitute Y _

/-- All the entries in the two tests are ordinary polynomials over ℂ in z. -/
structure Approx (P : FlowPole.Data) (L : M) (k : ℕ) where
  j : ℕ
  A : FlowPole.Data
  test : Test z k j (ramify P) (constant L + z • A)

variable {P : FlowPole.Data} {L : M} {k : ℕ}

theorem Approx.seed (t : Approx P L k) :
    ∃ X : HF, critical (path P) X ∧ low (-(k:ℚ)/12) X ∧ part (-(k:ℚ)/12) X=L := by
  have b := t.test.base incl
  rw [map_add,incl_constant,map_scaling,incl_z] at b
  exact JetTest.seed ⟨t.j,_,b⟩ (plug_parameter P)

/-- One may choose a different type of proof for each principal line. -/
def Certified (P : FlowPole.Data) (L : M) (k : ℕ) :=
  Nonempty (Approx P L k) ∨ ∃ b : Binary, b.Valid P L k

theorem Certified.seed (t : Certified P L k) :
    ∃ X : HF, critical (path P) X ∧ low (-(k:ℚ)/12) X ∧ part (-(k:ℚ)/12) X=L := by
  rcases t with h | ⟨b,w⟩
  · obtain ⟨w⟩ := h
    exact w.seed
  exact Binary.seed w

end SP03.Series.DiagPhase.Residual
end
