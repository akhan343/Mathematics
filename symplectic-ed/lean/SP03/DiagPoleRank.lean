module
public import SP03.DiagPoleScalars

/-! The principal part of the pole has rank two and lies in the left i-eigenspace. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPole
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 2500000

variable {K : Type} [Field K]
def unit11 : Bl K := !![1,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0]
def lead (K : Type) [Field K] : M K := fromBlocks 0 (-unit11) unit11 0
def pick : Matrix (Fin 2) I ℂ :=
  fromCols !![1,0,0,0;0,0,0,0] !![0,0,0,0;1,0,0,0]

theorem lead_rank : (lead ℂ).rank = 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0,-1;1,0]
  have p : pick * pickᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pick,Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_succ]
  have f : lead ℂ = pickᵀ * A * pick := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      norm_num [pick,A,lead,unit11,Matrix.mul_apply,Fin.sum_univ_succ]
  have a : A.rank = 2 := by
    rw [rank_of_det_ne_zero (by norm_num [A,det_fin_two]), Fintype.card_fin]
  have t : pick * lead ℂ * pickᵀ = A := by
    rw [f,Matrix.mul_assoc,Matrix.mul_assoc,p,Matrix.mul_one,← Matrix.mul_assoc,p,Matrix.one_mul]
  rw [← a]
  exact le_antisymm ((congrArg Matrix.rank f).le.trans
    ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)))
    ((congrArg Matrix.rank t.symm).le.trans
    ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)))

theorem lead_eig (i : K) : H i * lead K = i • lead K := by
  have u : h i * unit11 = i • unit11 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h,unit11]
  simp only [H,double,lead,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_neg,
    zero_add,add_zero,u,fromBlocks_smul,smul_zero,smul_neg,neg_zero]

theorem frame_lead {L R : M ℂ} (f : Frame L R e) :
    (L * lead ℂ * Rᵀ).rank = 2 ∧
    std 4 ℂ * (L * lead ℂ * Rᵀ) = e • (L * lead ℂ * Rᵀ) := by
  constructor
  · rw [← lead_rank]
    exact le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
      ((congrArg Matrix.rank (out f (lead ℂ)).symm).le.trans
      ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)))
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,f.eig,Matrix.mul_assoc L,lead_eig,
    Matrix.mul_smul, Matrix.smul_mul]

end SP03.Series.DiagPole
end
