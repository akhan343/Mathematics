module
public import SP03.JetFrameLyapBasic
public import SP03.JetFramePair

/-! An exact shear cancelling the apparent double pole in the linear term at trace zero. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

namespace Plan
variable {K : Type} [Field K] (p : Plan K)

/-- Add only the lower left block. The resulting normal equation has the same multiplier. -/
def shifted (t : K) : M K :=
  !![t⁻¹ • k,0,0,0;
     0,p.Z,1,0;
     p.O,p.S*p.Z-1,p.S,0;
     t • (k*p.Z*p.S*p.Z),t • (k*p.Oᵀ*p.Z),t • (k*p.Oᵀ),t • k]

def tilt : M K :=
  !![0,0,0,0;
     -(p.Z*p.Uᵀ)-p.B₀ᵀ,0,0,0;
     (p.S*p.Z-1)*p.Uᵀ+p.S*p.B₀ᵀ,-(p.O*p.U),-(p.O*p.B₀),-(p.O*p.C);
     0,k*(1-p.Oᵀ*(p.Z*p.A+p.Nᵀ)+p.Pᵀ),
       k*(p.Qᵀ-p.Oᵀ*(p.H-p.Z*p.N)-(p.Z*p.S*p.Z+p.Z*p.S*p.Z)),
       k*(p.Oᵀ*(p.Z-p.Z*p.P-p.Q))]

def bend : M K :=
  let W := k*p.Z*p.S*p.Z
  !![0,0,0,0;0,0,0,0;0,0,0,0;
     k*(p.Oᵀ*(p.Z*p.Uᵀ+p.B₀ᵀ)+p.Cᵀ),-(W*p.U),-(W*p.B₀),-(W*p.C)]

theorem shifted_sp (a : p.Valid) {t : K} (n : t ≠ 0) :
    tr (p.shifted t) * j * p.shifted t = j := by
  obtain ⟨S,Z,_,_⟩ := a
  ext i l : 1
  simp only [Matrix.mul_apply]
  fin_cases i <;> fin_cases l <;>
    simp [tr,shifted,j,Fin.sum_univ_succ,S,Z,k_tr,
      Matrix.mul_assoc,k_left,k_square,smul_smul,inv_mul_cancel₀ n,mul_inv_cancel₀ n] <;>
    noncomm_ring

theorem shifted_input {t : K} (n : t ≠ 0) :
    p.shifted t * g + h * p.shifted t * p.R t =
      p.finite + t • p.tilt + t^2 • p.bend := by
  ext i l : 1
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.smul_apply]
  fin_cases i <;> fin_cases l <;>
    simp [shifted,R,g,h,finite,tilt,bend,Fin.sum_univ_succ,Matrix.mul_add,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,k_square,smul_add,smul_sub,
      smul_smul,inv_mul_cancel₀ n,mul_inv_cancel₀ n,sq] <;>
    abel

theorem shifted_critical [CharZero K] {L R : Mat 4 K} {e t : K}
    (f : DiagPole.Frame L R e) (v : p.Valid) (n : t ≠ 0) (z : e ≠ 0) :
    critical (data L R (p.finite + t • p.tilt + t^2 • p.bend)) (basis L R (p.shifted t)) := by
  have b := congrArg join (p.shifted_sp v n)
  rw [join_mul,join_mul,join_tr,join_j] at b
  have c := f.critical_pair b (skew_form v e t)
  rw [← join_h,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    mul_inv_cancel₀ z,one_smul,← join_g,← join_mul,← join_mul,← join_mul,← join_add,
    p.shifted_input n] at c
  exact c
end Plan

end SP03.Series.JetFrame
end
