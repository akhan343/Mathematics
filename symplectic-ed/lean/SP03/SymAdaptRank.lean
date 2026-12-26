module
public import TauCeti.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Abel
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Splitting a projector using a Lagrangian frame of the predicted dimension. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.Adapt
open Matrix
set_option maxHeartbeats 600000
variable {K i r : Type} [Field K] [Fintype i] [DecidableEq i] [Fintype r] [DecidableEq r]

theorem full_projector {P : Matrix i i K} {L : Matrix i r K} {H : Matrix r i K}
    (pl : P * L = L) (hp : H * P = H) (hl : H * L = 1)
    (dim : P.rank = Fintype.card r) : L * H = P := by
  have h : LinearMap.range L.mulVecLin = LinearMap.range P.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · have e : P.mulVecLin.comp L.mulVecLin = L.mulVecLin := by rw [← mulVecLin_mul,pl]
      exact le_trans (le_of_eq (congrArg LinearMap.range e.symm)) (LinearMap.range_comp_le_range _ _)
    · rw [finrank_range_mulVecLin,finrank_range_mulVecLin,dim,← rank_one (R:=K),← hl]
      exact rank_mul_le_right _ _
  have e : L * H * P = P := by
    apply Matrix.toLin'.injective
    rw [toLin'_mul]
    apply LinearMap.ext
    intro x
    obtain ⟨y,b⟩ := (show P.mulVecLin x ∈ LinearMap.range L.mulVecLin from
      by rw [h]; exact ⟨x,rfl⟩)
    change (L*H).mulVecLin (P.mulVecLin x) = P.mulVecLin x
    rw [← b,← LinearMap.comp_apply,← mulVecLin_mul,Matrix.mul_assoc,hl,Matrix.mul_one]
  rwa [Matrix.mul_assoc,hp] at e

def supplement {R : Type} [CommRing R] (J : Matrix i i R) (L : Matrix i r R) (H : Matrix r i R) :=
  -(J * Hᵀ) + L * (H * (J * Hᵀ))

theorem lagrangian {P J : Matrix i i K} {L : Matrix i r K} {H : Matrix r i K}
    (ps : Pᵀ = P) (pj : P * J = J * P) (jj : J * J = -1)
    (pl : P * L = L) (hp : H * P = H) (hl : H * L = 1)
    (iso : Lᵀ * J * L = 0) (dim : P.rank = 2 * Fintype.card r) :
    L * H + supplement J L H * (Lᵀ * J) = P := by
  let B := supplement J L H
  have ph : P * Hᵀ = Hᵀ := by simpa [transpose_mul,ps] using congrArg Matrix.transpose hp
  have lp : Lᵀ * P = Lᵀ := by simpa [transpose_mul,ps] using congrArg Matrix.transpose pl
  have pb : P * B = B := by
    unfold B supplement
    rw [Matrix.mul_add,Matrix.mul_neg,← Matrix.mul_assoc,pj,Matrix.mul_assoc,ph,
      ← Matrix.mul_assoc P L,pl]
  have hb : H * B = 0 := by
    unfold B supplement
    rw [Matrix.mul_add,Matrix.mul_neg,← Matrix.mul_assoc H L,hl,Matrix.one_mul,neg_add_cancel]
  have lb : Lᵀ * J * B = 1 := by
    unfold B supplement
    have t : Lᵀ * Hᵀ = 1 := by rw [← transpose_mul,hl,transpose_one]
    rw [Matrix.mul_add,← Matrix.mul_assoc _ L,iso,Matrix.zero_mul,add_zero,Matrix.mul_neg,
      Matrix.mul_assoc,← Matrix.mul_assoc J,jj,Matrix.neg_mul,Matrix.one_mul,Matrix.mul_neg,
      neg_neg,t]
  change L * H + B * (Lᵀ * J) = P
  rw [← fromCols_mul_fromRows]
  refine full_projector ?_ ?_ ?_ ?_
  · rw [mul_fromCols,pl,pb]
  · rw [fromRows_mul,hp,Matrix.mul_assoc,← pj,← Matrix.mul_assoc,lp]
  · rw [fromRows_mul_fromCols,hl,hb,iso,lb,fromBlocks_one]
  · rw [Fintype.card_sum,dim,two_mul]

end SP03.SymmetricCut.Place.Adapt
end
