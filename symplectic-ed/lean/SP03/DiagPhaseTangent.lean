module
public import SP03.DiagPhaseExhaust

/-! No eigenconic direction annihilates the image of the data differential at a finite critical matrix. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 2500000

variable {d : I → ℂ} {X W S : ComplexMat 4} {e : ℂ}

abbrev J := std 4 ℂ
abbrev M := ComplexMat 4

theorem dw_balance (a : AlgebraicIndependent ℚ d) (n : e*e= -1)
    (s : J*W=e • W) (h : Direction d W) : Balance (diagonal d*W) := by
  have k := skew_core a n s h
  have u := lift_core a n s h.left
  let A := diagonal d * AlgBridge.L d e
  have t : diagonal d*W*J= -(e • (A*core d W*Aᵀ)) := by
    conv => lhs; rw [← u]
    unfold A
    rw [lift,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (AlgBridge.R d e),
        left_dual a n,Matrix.mul_neg,Matrix.mul_smul]
  apply (bal_skew _).mp
  change skew (diagonal d*W*J)
  rw [skew,t,transpose_neg,transpose_smul,transpose_mul,transpose_transpose,transpose_mul,
    k,Matrix.neg_mul,Matrix.mul_neg,smul_neg,← Matrix.mul_assoc]

theorem invariant_zero (a : AlgebraicIndependent ℚ d) (n : e*e= -1)
    (s : J*W=e • W) (h : Direction d W) (R : M)
    (b : (R*W)*J=J*(R*W)) : R*W=0 := by
  let c (j : Fin 4) := e*ratio d j
  have r (i : I) (j : Fin 4) : (R*W) i (.inr j)=c j*(R*W) i (.inl j) := by
    simp only [Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [col_eigen a n s h.left]
    unfold c
    ring
  have u (i : I) (j : Fin 4) : (J*(R*W)) i (.inr j)=c j*(J*(R*W)) i (.inl j) := by
    rw [Matrix.mul_apply,show (J*(R*W)) i (.inl j) = ∑ k, J i k * (R*W) k (.inl j) from Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [r]
    ring
  have z (i : I) (j : Fin 4) : (R*W) i (.inl j)=0 := by
    have v := u i j
    rw [← b] at v
    have k (A : M) : (A*J) i (.inl j) = -A i (.inr j) ∧
        (A*J) i (.inr j) = A i (.inl j) := by
      simp [J,std_blocks,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
    rw [(k _).1,(k _).2,r] at v
    apply (mul_eq_zero.mp (show mass d j * (R*W) i (.inl j)=0 from ?_)).resolve_left (mass_ne a j)
    have q : c j*c j= -(ratio d j*ratio d j) := by
      rw [show c j=e*ratio d j from rfl,mul_mul_mul_comm,n,neg_one_mul]
    unfold mass
    linear_combination v - (R*W) i (.inl j)*q
  ext i (j|j)
  · exact z i j
  rw [r,z,mul_zero,Matrix.zero_apply]

theorem not_balanced (a : AlgebraicIndependent ℚ d) (n : e*e= -1)
    (s : J*W=e • W) (h : Direction d W) (x : Sp X)
    (k : (Xᵀ*W)ᵀ=Xᵀ*W) (b : Balance (Xᵀ*W)) : False := by
  rw [Balance,k] at b
  have z := invariant_zero a n s h Xᵀ b
  have r := congrArg (fun R => X * J * R) z
  rw [← Matrix.mul_assoc,sp_reverse x,Matrix.mul_zero,s] at r
  exact smul_ne_zero (left_ne_zero_of_mul (n.trans_ne (neg_ne_zero.mpr one_ne_zero))) h.nz r

end SP03.Series.DiagPhase
end
