module
public import SP03.JetFrameBase

/-! Exact cancellation of all negative powers in the transformed datum. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame.Plan
open Matrix
set_option maxHeartbeats 4200000
variable {K : Type} [Field K] (p : Plan K)

def finite : M K :=
  !![0,k*p.U,k*p.B₀,k*p.C;
     -(1+1),p.Z*p.A+p.Nᵀ,p.H-p.Z*p.N,p.Z+p.Z*p.P+p.Q;
     0,p.A-p.S*(p.Z*p.A+p.Nᵀ),-p.O-p.O-p.N-p.S*(p.H-p.Z*p.N),
       p.S*p.Z-1+p.P-p.S*(p.Z*p.P+p.Q);
     0,0,0,1]

def linear : M K :=
  !![0,0,0,0;
     -(p.Z*p.Uᵀ)-p.B₀ᵀ,0,0,0;
     (p.S*p.Z-1)*p.Uᵀ+p.S*p.B₀ᵀ,-(p.O*p.U),-(p.O*p.B₀),-(p.O*p.C);
     0,k*(1-p.Oᵀ*(p.Z*p.A+p.Nᵀ)+p.Pᵀ),k*(p.Qᵀ-p.Oᵀ*(p.H-p.Z*p.N)),
       k*(p.Oᵀ*(p.Z-p.Z*p.P-p.Q))]

def quadratic : M K :=
  !![0,0,0,0;0,0,0,0;0,0,0,0;k*(p.Oᵀ*(p.Z*p.Uᵀ+p.B₀ᵀ)+p.Cᵀ),0,0,0]

theorem moving {t : K} (n : t ≠ 0) :
    p.Y t * g + h * p.Y t * p.R t = p.finite + t • p.linear + t^2 • p.quadratic := by
  ext i l : 1
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.smul_apply]
  fin_cases i <;> fin_cases l <;>
    simp [Y,R,g,h,finite,linear,quadratic,Fin.sum_univ_succ,Matrix.mul_add,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,k_square,smul_add,smul_sub,
      smul_smul,inv_mul_cancel₀ n,mul_inv_cancel₀ n,sq] <;>
    abel

end SP03.Series.JetFrame.Plan
end
