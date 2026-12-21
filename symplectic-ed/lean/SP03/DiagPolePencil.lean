module
public import SP03.DiagPolePlan

/-! Two Laurent pencils. The off-diagonal blocks couple the two symplectic pairs of pairs. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPole
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 2500000

namespace Plan
variable {K : Type} [Field K]

def fixed (x : Plan K) : Bl K :=
  !![0,0,0,0;0,x.z,1,0;x.o,x.z*x.s-1,x.s,0;0,0,0,0]
def travel (x : Plan K) (t : K) : Bl K :=
  !![t⁻¹,0,0,0;0,0,0,0;0,0,0,0;0,t*x.z*x.o,t*x.o,t]
def core (x : Plan K) (i : K) : Bl K :=
  !![0,0,-i,0;0,0,-x.n,x.p;i,x.n,0,x.q;0,-x.p,-x.q,0]
def side (x y : Plan K) (i t : K) : Bl K :=
  !![0,t*x.u,t*x.b,t*x.c;t*y.u,0,0,0;t*y.b,0,0,0;t*y.c,0,0,i*t⁻¹]

def Y (x y : Plan K) (t : K) : M K :=
  fromBlocks x.fixed (-y.travel t) (x.travel t) y.fixed

def T (x y : Plan K) (i t : K) : M K :=
  fromBlocks (x.core i) (y.side x i t) (-x.side y i t) (y.core i)

theorem core_skew (x : Plan K) (i : K) : (x.core i)ᵀ = -x.core i := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [core]
theorem side_tr (x y : Plan K) (i t : K) : (x.side y i t)ᵀ = y.side x i t := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [side]

theorem T_skew (x y : Plan K) (i t : K) : skew (x.T y i t) := by
  simp [skew,T,fromBlocks_transpose,core_skew,side_tr,fromBlocks_neg]

theorem on_pair (x : Plan K) {t : K} (n : t≠0) :
    x.fixedᵀ * form * x.fixed + (x.travel t)ᵀ * form * x.travel t = form := by
  have b := inv_mul_cancel₀ n
  ext k l
  simp only [Matrix.add_apply,Matrix.mul_apply,transpose_apply]
  fin_cases k <;> fin_cases l <;>
    simp [form,fixed,travel,Fin.sum_univ_succ] <;> grind only

theorem cross_one (x y : Plan K) (t : K) : x.fixedᵀ * form * y.travel t = 0 := by
  ext k l
  simp only [Matrix.mul_apply,transpose_apply]
  fin_cases k <;> fin_cases l <;>
    simp [form,fixed,travel,Fin.sum_univ_succ]
theorem cross_two (x y : Plan K) (t : K) : (x.travel t)ᵀ * form * y.fixed = 0 := by
  ext k l
  simp only [Matrix.mul_apply,transpose_apply]
  fin_cases k <;> fin_cases l <;>
    simp [form,fixed,travel,Fin.sum_univ_succ]

theorem Y_sp (x y : Plan K) {t : K} (n : t ≠ 0) :
    (x.Y y t)ᵀ * J K * x.Y y t = J K := by
  simp only [Y,J,double,fromBlocks_transpose,fromBlocks_multiply,Matrix.mul_zero,zero_add,
    add_zero,transpose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg,cross_one,cross_two,
    neg_zero,on_pair _ n]
  rw [add_comm _ (y.fixedᵀ*form*y.fixed),on_pair _ n]
end Plan

end SP03.Series.DiagPole
end
