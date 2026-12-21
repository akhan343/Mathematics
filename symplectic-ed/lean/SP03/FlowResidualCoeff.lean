module
public import SP03.FlowResidualLift

/-! Finite coefficient tests for pole lifting without solving a polynomial inverse system. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.Residual
open Matrix DiagonalLoss PrimeLift FlowPole
set_option maxHeartbeats 2500000

open Polynomial
variable {P : FlowPole.Data} {L : M} {j k : ℕ}

theorem det_order {p : Ring}
    (h : ∀ n<j, p.coeff n = 0) (w : p.coeff j ≠ 0) :
    ∃ (u : Ringˣ) (a : Ring), p=z^j*((u:Ring)+z*a) := by
  obtain ⟨q,e⟩ := X_pow_dvd_iff.mpr h
  have q₀ : q.coeff 0 ≠ 0 := by
    have b := coeff_X_pow_mul q j 0
    rw [zero_add,← e] at b
    rwa [← b]
  obtain ⟨a,t⟩ := X_dvd_iff.mpr (show (q-C (q.coeff 0)).coeff 0 = 0 by
    rw [coeff_sub,coeff_C_zero,sub_self])
  let u := Units.map (C : ℂ →+* Ring).toMonoidHom (Units.mk0 _ q₀)
  refine ⟨u,a,?_⟩
  change p=X^j*(C (q.coeff 0)+X*a)
  rw [e,← t,add_sub_cancel]

def vanishes (R : FlowPole.Data) (n : ℕ) :=
  ∀ i l, ∀ a<n, (R i l).coeff a = 0

/-- Each entry is tested only through degree 2j. The determinant is
tested through degree j. Neither quotient polynomials nor a matrix
inverse occur among the required witnesses. -/
def CoeffTest (P : FlowPole.Data) (L : M) (k : ℕ) :=
  ∃ (j : ℕ) (A : FlowPole.Data),
    let R := constant L + z • A
    let p := (jac (z^k • ramify P) R).det
    vanishes (homogenized (z^k) (ramify P) R) (2*j+1) ∧
    (∀ i<j, p.coeff i = 0) ∧ p.coeff j ≠ 0

theorem factor {R : FlowPole.Data} (f : vanishes R (2*j+1)) :
    ∃ D : FlowPole.Data, R=(z^(j+1)*z^j) • D := by
  choose D h using fun i l => X_pow_dvd_iff.mpr (f i l)
  refine ⟨Matrix.of D,?_⟩
  rw [← pow_add,show j+1+j=2*j+1 by omega]
  exact Matrix.ext h

theorem CoeffTest.certified (t : CoeffTest P L k) : Certified P L k := by
  obtain ⟨j,A,e,h,w⟩ := t
  obtain ⟨u,a,r⟩ := det_order h w
  obtain ⟨v⟩ := by_det (factor e) a u r
  exact Or.inl ⟨⟨j,A,v⟩⟩

theorem CoeffTest.seed (t : CoeffTest P L k) :
    ∃ X : HF, critical (path P) X ∧ low (-(k:ℚ)/12) X ∧ part (-(k:ℚ)/12) X=L :=
  t.certified.seed

end SP03.Series.DiagPhase.Residual
end
