module
public import SP03.DiagPoleRoots

/-! The principal coefficient in the adapted frames agrees with the normalized conic parametrization. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPole
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 2500000

open AlgBridge
variable {d : I → ℂ} {t g : ℂ}

def outer (p q : Pair) : Bl ℂ := p.L * unit11 * q.Rᵀ

theorem outer_apply (p q : Pair) (i j : Fin 4) : outer p q i j =
    ![p.n,p.m,e*p.n,e*p.m] i * ![q.b*q.n,q.d*q.m,e*q.a*q.n,e*q.c*q.m] j := by
  fin_cases i <;> fin_cases j <;>
    simp [outer,Matrix.mul_apply,Fin.sum_univ_succ,unit11,Pair.L,Pair.R]

theorem block_lead (p q : Pair) :
    double p.L q.L * lead ℂ * (double p.R q.R)ᵀ =
    fromBlocks 0 (-outer p q) (outer q p) 0 := by
  simp only [lead,double,fromBlocks_transpose,fromBlocks_multiply,Matrix.zero_mul,
    Matrix.mul_zero,zero_add,add_zero,Matrix.neg_mul,Matrix.mul_neg,neg_zero,transpose_zero,outer]

theorem profile (v : AlgebraicIndependent ℚ d) (a : t^2=1) (b : g^2= -1) :
    let p := leftPair v a b
    let q := rightPair v b
    double p.L q.L * lead ℂ * (double p.R q.R)ᵀ =
    (family d e t 1 g 0).submatrix mark mark := by
  dsimp only
  rw [block_lead,family,blocks_lift d Complex.I_mul_I]
  have n (i : Fin 4) : minus d i ≠ 0 := (Gauge.Plane.distinct_data v).1 _
  have i2 : e^2= -1 := e2
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp [mark,route,outer_apply,invB,pull,undoMat,blade,six,ratio,
       leftPair,rightPair,partner,root] <;>
    field_simp [n,scaleRoot_ne v] <;> grind only

theorem realized_family (v : AlgebraicIndependent ℚ d) (a : t^2=1) (b : g^2= -1) :
    Realizes d (family d e t 1 g 0) := by
  have w := shuffle_diag v a b
  obtain ⟨f,c⟩ := join_frames _ _ shuffle shuffle_orth shuffle_std w
  have r := from_frame f c
  have k : shuffle * shuffleᵀ = 1 := mul_eq_one_comm.mp shuffle_orth
  rw [transpose_mul, Matrix.mul_assoc shuffle,← Matrix.mul_assoc,Matrix.mul_assoc shuffle,
      ← Matrix.mul_assoc, Matrix.mul_assoc shuffle (_ * lead ℂ),
      profile v a b,← shuffled] at r
  rw [← Matrix.mul_assoc shuffle (_ * _),← Matrix.mul_assoc,k,Matrix.one_mul,
    Matrix.mul_assoc,k,Matrix.mul_one] at r
  exact r

end SP03.Series.DiagPole
end
