module
public import SP03.JetFrameJoin

/-! The block ansatz in the original symplectic coordinates. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] {L R : Mat 4 K} {e t : K} {p : Plan K}

def data (L R : Mat 4 K) (A : M K) := L * join A * DiagPole.back R
def basis (L R : Mat 4 K) (A : M K) := L * join A * Rᵀ

def solution (L R : Mat 4 K) (p : Plan K) (t : K) := basis L R (p.Y t)

def multiplier (R : Mat 4 K) (p : Plan K) (e t : K) :=
  (DiagPole.back R)ᵀ * (e⁻¹ • join (p.R t)) * DiagPole.back R

def input (L R : Mat 4 K) (p : Plan K) (t : K) :=
  data L R p.finite + t • data L R p.linear + t^2 • data L R p.quadratic

theorem in_form (v : p.Valid) (n : t ≠ 0) :
    (join (p.Y t))ᵀ * DiagPole.J K * join (p.Y t) = DiagPole.J K := by
  have a := congrArg join (p.symplectic v n)
  rwa [join_mul,join_mul,join_tr,join_j] at a

theorem skew_form (v : p.Valid) (e t : K) : skew (e⁻¹ • join (p.R t)) := by
  rw [skew,transpose_smul,← join_tr,p.skew v,join_neg,smul_neg]

theorem multiplier_skew (R : Mat 4 K) (v : p.Valid) (e t : K) :
    skew (multiplier R p e t) := by
  have a := skew_form v e t
  rw [skew] at a
  simp only [multiplier,skew,transpose_mul,transpose_transpose,a,Matrix.mul_assoc,
    Matrix.neg_mul,Matrix.mul_neg]

theorem solution_sp (f : DiagPole.Frame L R e) (v : p.Valid) (n : t ≠ 0) :
    Sp (solution L R p t) := f.sp (in_form v n)

theorem solution_expansion (L R : Mat 4 K) (p : Plan K) (t : K) :
    solution L R p t = t⁻¹ • (L * DiagPole.lead K * Rᵀ) +
      basis L R p.middle + t • basis L R p.last := by
  rw [solution,basis,p.expansion,join_add,join_add,join_smul,join_smul,join_lead]
  simp only [basis,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem input_expansion (L R : Mat 4 K) (p : Plan K) (n : t ≠ 0) (z : e ≠ 0) :
    L * (join (p.Y t) * DiagPole.G K + DiagPole.H e * join (p.Y t) *
      (e⁻¹ • join (p.R t))) * DiagPole.back R = input L R p t := by
  rw [← join_h,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    mul_inv_cancel₀ z,one_smul,← join_g,← join_mul,← join_mul,← join_mul,← join_add,
    p.moving n,join_add,join_add,join_smul,join_smul]
  simp only [input,data,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem normal_pair (f : DiagPole.Frame L R e) (p : Plan K) (n : t ≠ 0) (z : e ≠ 0) :
    input L R p t = solution L R p t +
      std 4 K * solution L R p t * multiplier R p e t := by
  have b : Rᵀ * (DiagPole.back R)ᵀ = 1 := by
    rw [← transpose_mul,DiagPole.back_left f.right,transpose_one]
  rw [← input_expansion L R p n z,← f.metric,Matrix.mul_add,Matrix.add_mul]
  simp only [solution,basis,multiplier,Matrix.mul_assoc]
  rw [DiagPole.back_right f.right,Matrix.mul_one,← Matrix.mul_assoc Rᵀ,b,Matrix.one_mul,
    ← Matrix.mul_assoc (std 4 K),f.eig,Matrix.mul_assoc]

theorem critical_pair [CharZero K] (f : DiagPole.Frame L R e)
    (v : p.Valid) (n : t ≠ 0) (z : e ≠ 0) : critical (input L R p t) (solution L R p t) := by
  rw [← input_expansion L R p n z]
  exact f.critical_pair (in_form v n) (skew_form v e t)

theorem constant_eq {D : Mat 4 K} (f : DiagPole.Frame L R e)
    (u : D * R = L * join p.finite) : data L R p.finite = D := by
  rw [data,← u,Matrix.mul_assoc,DiagPole.back_right f.right,Matrix.mul_one]

end SP03.Series.JetFrame
end
