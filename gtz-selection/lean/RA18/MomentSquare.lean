module
public import RA18.Moments
public import RA18.FourthScalars
public import RA18.MomentAux
@[expose] public section
/-! Completing the operator square in Lewis coordinates. -/
open Matrix
noncomputable section
namespace RA18.Fourth

def squareOp (P : Op) (C : Mat) (s : ℝ) : Op :=
  P + (3*s/2) • jordan (G C) - c0 s (xx C) (usq C / 6) • (1 : Op)

theorem square_symm (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm) (s : ℝ) :
    (squareOp (X - sqr E) C s).IsSymm :=
  ((P_symm X h).add ((jordan_symm C hC).smul _)).sub (isSymm_one.smul _)

private lemma trace_square (P V : Op) (t c : ℝ) :
    let Y := P + t • V - c • (1 : Op)
    (P*Y*Y).trace = (P*P*P).trace + 2*t*(P*P*V).trace - 2*c*(P*P).trace +
      t^2*(P*V*V).trace - 2*t*c*(P*V).trace + c^2*P.trace := by
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_sub,trace_smul,smul_eq_mul,
    trace_mul_cycle P V P]
  ring

private lemma link_forms (P : Op) (hP : P.IsSymm) (C : Mat) :
    let H := P *ᵥ bvec C
    let W := mean C • bvec C - U C
    (W ⬝ᵥ P *ᵥ W) = (G C ⬝ᵥ P *ᵥ G C) / 4 +
      (3/4)*xx C*(bvec C ⬝ᵥ H) - 3*mean C*(U C ⬝ᵥ H) := by
  have he : (bvec C ⬝ᵥ P *ᵥ U C) = (U C ⬝ᵥ P *ᵥ bvec C) := by
    rw [dotProduct_mulVec,← mulVec_transpose,hP.eq,dotProduct_comm]
  simp only [G,xx,mulVec_sub,mulVec_add,mulVec_smul,dotProduct_add,dotProduct_sub,
    add_dotProduct,sub_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul,he]
  ring

theorem complete_square (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm) (s : ℝ) :
    let P := X - sqr E
    let Y := squareOp P C s
    let a := mean C
    let x := xx C
    let u := usq C
    let c := c0 s x (u / 6)
    let H := P *ᵥ bvec C
    objective X C s = 18 - 18*s*x - 6*s*u + 9*s^2*(x-u/6)^2 - s^3*C.det^2 -
      4*c^2 + 3*s*(bvec C ⬝ᵥ H) - 2*s*(H ⬝ᵥ H) +
      s^2*((3/4)*x*(bvec C ⬝ᵥ H) - 3*a*(U C ⬝ᵥ H) - (3/4)*(G C ⬝ᵥ G C)) +
      (2/3)*(P*Y*Y).trace := by
  have hj := tr_jordan X (G C) h (g_symm C hC) (g_trace C hC)
  have hj₂ := tr_jordan_sq X (G C) h (g_symm C hC) (g_trace C hC)
  simp only [objective,moment1 X C h hC,moment2 X C h hC,moment3 X h,
    squareOp,trace_square,tr_k X h,hj,hj₂,link_forms _ (P_symm X h) C,c0]
  ring

end RA18.Fourth

