module
public import SP03.JetFrameSpinTest

/-! The three corner entries seen by the two obstruction functionals. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3100000
variable {P T : M ℂ} {q a b c d f u v : B ℂ}

def twistHalf (u f : B ℂ) := (1/2:ℂ) • (u*f+fᵀ*u)

theorem spinAccel_blocks (s : Shape P) (hR : P 2 2 = 0)
    (T : M ℂ) (a b c d f u v : B ℂ) :
    let E := spinAccel P T (actA a b c d) (spinB f u) (actC v)
    E 3 0 = (canonical P).quadratic 3 0 + cᵀ*P 2 1*f + twistHalf u f ∧
    E 3 2 = linearDeriv P T 3 2 - (1/2:ℂ) • (v*P 0 2) - (cᵀ*P 2 3+aᵀ)*fᵀ ∧
    E 2 0 = linearDeriv P T 2 0 + dᵀ*P 2 1*f + P 2 3*twistHalf u f := by
  have q₂ : (canonical P).quadratic 3 2 = 0 := rfl
  have q₃ : (canonical P).quadratic 2 0 = 0 := rfl
  dsimp only
  simp only [spinAccel,Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.mul_apply]
  simp [s.col,s.row,hR,Fin.sum_univ_succ,actA,spinB,actC,linearDeriv_30,q₂,q₃,
    twistHalf,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,smul_add]
  constructor <;> abel

theorem first_blocks (s : Shape P) (hR : P 2 2 = 0) (t : FreeBlocks T)
    (z : T + (canonical P).linear + actC v * anchor + actA a b c d * P + P * spinB f u = 0) :
    P 2 1*f = -(canonical P).linear 2 0 ∧
    cᵀ*P 2 1 = (canonical P).linear 3 1 - u ∧
    cᵀ*P 2 3 + aᵀ = (canonical P).linear 3 3 ∧
    dᵀ*P 2 1 + P 2 3*u = T 2 1 + (canonical P).linear 2 1 := by
  have h (i l : Fin 4) := congrArg (fun Y : M ℂ => Y i l) z
  have w := And.intro (h 2 0) (And.intro (h 3 1) (And.intro (h 3 3) (h 2 1)))
  simp only [Matrix.add_apply,Matrix.mul_apply] at w
  simp [s.col,s.row,t.col,t.row,hR,Fin.sum_univ_succ,actA,spinB,actC,anchor] at w
  obtain ⟨x,y,z,l⟩ := w
  refine ⟨?_,?_,?_,?_⟩
  · exact eq_neg_of_add_eq_zero_right x
  · linear_combination (norm := abel) -y
  · linear_combination (norm := abel) -z
  · linear_combination (norm := abel) -l

end SP03.Series.JetFrame
end
