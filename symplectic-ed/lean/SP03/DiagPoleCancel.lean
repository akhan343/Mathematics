module
public import SP03.DiagPolePencil

/-! The apparent poles in the datum cancel identically, including when the two blocks have different parameters. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPole
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 2500000

namespace Plan
variable {K : Type} [Field K]
def quad (x : Plan K) (i : K) : Bl K :=
  !![0,0,0,0;0,0,0,0;0,0,0,0;-i*(x.b*x.o+x.c+x.o*x.u*x.z),0,0,0]
def lin (x y : Plan K) (i : K) : Bl K :=
  !![0,0,0,0;
     -i*(y.b+y.u*y.z),0,0,0;
     i*(y.b*y.s+y.s*y.u*y.z-y.u),i*y.o*x.u,i*x.b*y.o,i*x.c*y.o;
     0, 1+i*(x.p-x.n*x.o), i*(x.n*x.o*x.z+x.q),x.o*(x.z-i*(x.p*x.z+x.q))]

theorem diagonal_series (x y : Plan K) {i t : K} (w : i^2= -1) (n : t ≠ 0) :
    x.fixed*gram + (h i*x.fixed*x.core i + h i*y.travel t*x.side y i t) =
    x.finitePart i + t^2 • y.quad i := by
  have u := inv_mul_cancel₀ n
  ext k l
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  fin_cases k <;> fin_cases l <;>
    simp [fixed,core,side,gram,h,travel,finitePart,quad,Fin.sum_univ_succ] <;> grind only

theorem moving_series (x y : Plan K) {i t : K} (w : i^2= -1) (n : t ≠ 0) :
    x.travel t*gram + (h i*x.travel t*x.core i + -(h i*y.fixed*x.side y i t)) =
      t • x.lin y i := by
  have u := inv_mul_cancel₀ n
  ext k l
  simp only [Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  fin_cases k <;> fin_cases l <;>
    simp [fixed,core,side,gram,h,travel,lin,Fin.sum_univ_succ] <;> grind only

def linearPart (x y : Plan K) (i : K) : M K :=
  fromBlocks 0 (-y.lin x i) (x.lin y i) 0

theorem moving (x y : Plan K) {i t : K} (w : i^2= -1) (n : t ≠ 0) :
    x.Y y t * G K + H i * x.Y y t * x.T y i t =
    double (x.finitePart i) (y.finitePart i) + t • x.linearPart y i +
      t^2 • double (y.quad i) (x.quad i) := by
  have r : -(y.travel t * gram) + (-(h i * y.travel t * y.core i) + h i * x.fixed * y.side x i t)
      = t • (-y.lin x i) := by
    rw [smul_neg,← moving_series y x w n]; abel
  simp only [Y,T,G,H,double,linearPart,fromBlocks_multiply,fromBlocks_add,fromBlocks_smul,
    Matrix.mul_zero,Matrix.zero_mul,smul_zero,zero_add,add_zero,
    Matrix.neg_mul,Matrix.mul_neg,neg_neg,neg_zero,diagonal_series _ _ w n,moving_series _ _ w n]
  rw [add_comm (h i * x.travel t * y.side x i t), add_comm (h i * x.fixed * y.side x i t),
    r, diagonal_series _ _ w n]
end Plan

end SP03.Series.DiagPole
end
