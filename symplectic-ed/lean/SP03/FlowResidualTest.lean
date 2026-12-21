module
public import SP03.FlowPoleCount

/-! Finite Newton certificates for the homogenized square system. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.Residual
open Matrix DiagonalLoss PrimeLift FlowPole
set_option maxHeartbeats 2500000

abbrev Square (R : Type) := Matrix (Entry 4) (Entry 4) R
variable {R S : Type} [CommRing R] [CommRing S]
def vec (A : Mat 4 R) (i : Entry 4) := A i.1 i.2

def act (B : Square R) (H : Mat 4 R) : Mat 4 R :=
  of fun i j => (B *ᵥ vec H) (i,j)

theorem jac_vec (U X H : Mat 4 R) :
    jac U X *ᵥ vec H = vec (PrimeLift.slope U X H) := by
  let b := Matrix.stdBasis R (Idx 4) (Idx 4)
  have j : jac U X = LinearMap.toMatrix b b (PrimeLift.op U X) := by
    ext ⟨i,k⟩ ⟨l,n⟩
    rw [LinearMap.toMatrix_apply,show b (l,n) = _ from Matrix.stdBasis_eq_single R l n]
    rfl
  rw [j]
  exact LinearMap.toMatrix_mulVec_repr b b (PrimeLift.op U X) H

theorem precondition {B C : Square R} {U X : Mat 4 R} {s : R} {j : ℕ}
    (h : jac U X * B = s^j • (1+s • C)) (Z : Mat 4 R) :
    PrimeLift.slope U X (act B Z) = s^j • (Z+s • act C Z) := by
  have v : vec (act B Z) = B *ᵥ vec Z := rfl
  have p := (jac_vec U X (act B Z)).symm
  rw [v,mulVec_mulVec,h,smul_mulVec,add_mulVec,one_mulVec,smul_mulVec] at p
  exact Matrix.ext fun i k => congrFun p (i,k)

/-- Two polynomial identities. The second is only a right inverse modulo
the next power, so the exponent need not be the order of the determinant. -/
structure Test (s : R) (k j : ℕ) (U X : Mat 4 R) where
  D : Mat 4 R
  B : Square R
  C : Square R
  error : homogenized (s^k) U X = (s^(j+1)*s^j) • D
  inverse : jac (s^k • U) X * B = s^j • (1+s • C)

variable {s : R} {k j : ℕ} {U X : Mat 4 R}

theorem by_det (h : ∃ D, homogenized (s^k) U X = (s^(j+1)*s^j) • D)
    (a : R) (u : Rˣ) (e : (jac (s^k • U) X).det = s^j * (↑u+s*a)) :
    Nonempty (Test s k j U X) := by
  obtain ⟨D,r⟩ := h
  let J := jac (s^k • U) X
  refine ⟨⟨D,(↑u⁻¹ : R) • J.adjugate,((↑u⁻¹ : R)*a) • 1,r,?_⟩⟩
  rw [Matrix.mul_smul,show jac (s^k • U) X = J from rfl,mul_adjugate,show J.det = _ from e,
    smul_smul,smul_smul,smul_add,smul_smul,← add_smul]
  congr 1
  linear_combination s^j * u.inv_mul

def Test.next (t : Test s k j U X) (Z : Mat 4 R) :=
  -(act t.C (Z-t.D) + quadratic (act t.B (Z-t.D)))

theorem Test.identity (t : Test s k j U X) (Z : Mat 4 R) :
    homogenized (s^k) U (X+s^(j+1) • act t.B (Z-t.D)) =
      (s^(j+1)*s^j) • (Z-s • t.next Z) := by
  have q : (s^(j+1))^2 = (s^(j+1)*s^j)*s := by rw [sq,mul_assoc,← pow_succ]
  have e := t.error
  rw [homogenized] at e
  rw [homogenized,PrimeLift.expansion,add_right_comm (_+_) _ ((1-_) • _),add_right_comm _ _ ((1-_) • _),e,
    precondition t.inverse,smul_smul,q,Test.next,smul_neg,sub_neg_eq_add]
  simp only [smul_add,smul_sub,smul_smul]
  abel

end SP03.Series.DiagPhase.Residual
end
