module
public import SP03.PlaneLarge

/-! Restriction and extension of central matrices on coordinate pairs. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


variable {n : ℕ} (f : Fin n ↪ Fin m) {d : Idx m → ℂ}

def extendBy (Y : ComplexMat n) := slot f ℂ*Y*(slot f ℂ)ᵀ
def restrictTo (X : ComplexMat m) := (slot f ℂ)ᵀ*X*slot f ℂ
def proj := slot f ℂ*(slot f ℂ)ᵀ

theorem restrict_extend (Y : ComplexMat n) : restrictTo f (extendBy f Y) = Y := by
  rw [extendBy,restrictTo,← Matrix.mul_assoc,← Matrix.mul_assoc,slot_one,Matrix.one_mul,
    Matrix.mul_assoc,slot_one,Matrix.mul_one]
theorem extend_restrict (X : ComplexMat m) : extendBy f (restrictTo f X) = proj f*X*proj f := by
  simp only [extendBy,restrictTo,proj,Matrix.mul_assoc]
theorem extend_tr (Y : ComplexMat n) : (extendBy f Y)ᵀ=extendBy f Yᵀ := by
  simp only [extendBy,transpose_mul,transpose_transpose,Matrix.mul_assoc]
theorem extend_inj : Function.Injective (extendBy f) :=
  Function.LeftInverse.injective (restrict_extend f)
theorem extend_zero : extendBy f 0=0 := by simp [extendBy]
theorem extend_rank (Y : ComplexMat n) : (extendBy f Y).rank=Y.rank := by
  have t := (rank_mul_le_left ((slot f ℂ)ᵀ*extendBy f Y) (slot f ℂ)).trans
    (rank_mul_le_right _ _)
  exact le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
    ((congrArg Matrix.rank (restrict_extend f Y)).symm.le.trans t)

theorem slotStd : std m ℂ*slot f ℂ=slot f ℂ*std n ℂ := by
  rw [Slice.Four.stdJ,Slice.Four.stdJ,J_slot]
theorem stdSlot : (slot f ℂ)ᵀ*std m ℂ=std n ℂ*(slot f ℂ)ᵀ := by
  rw [Slice.Four.stdJ,Slice.Four.stdJ,slot_J]

theorem norm_iff (Y : ComplexMat n) : normalEq (extendBy f Y) (diagonal d-extendBy f Y) ↔
    normalEq Y (diagonal (d ∘ ii f)-Y) := by
  have z : (extendBy f Y)ᵀ*std m ℂ*extendBy f Y = extendBy f (Yᵀ*std n ℂ*Y) := by
    rw [extend_tr,extendBy,extendBy,extendBy,Matrix.mul_assoc _ _ (std m ℂ),stdSlot]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (slot f ℂ)ᵀ (slot f ℂ),slot_one,
      Matrix.one_mul]
  have h : (diagonal d-extendBy f Y)ᵀ*slot f ℂ=
      slot f ℂ*(diagonal (d ∘ ii f)-Y)ᵀ := by
    rw [transpose_sub,transpose_sub,diagonal_transpose,diagonal_transpose,extend_tr,
      Matrix.sub_mul,diag_slot,extendBy,Matrix.mul_assoc _ _ (slot f ℂ),
      slot_one,Matrix.mul_one,Matrix.mul_sub]
  have b : (diagonal d-extendBy f Y)ᵀ*extendBy f Y*std m ℂ=
      extendBy f ((diagonal (d ∘ ii f)-Y)ᵀ*Y*std n ℂ) := by
    conv => lhs; lhs; rhs; unfold extendBy
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.mul_assoc _ (slot f ℂ)ᵀ,stdSlot]
    simp only [extendBy,Matrix.mul_assoc]
  have minus (V : ComplexMat n) : -(extendBy f V)=extendBy f (-V) := by
    rw [extendBy,extendBy,Matrix.mul_neg,Matrix.neg_mul]
  rw [normalEq,normalEq,z,b,skew,skew,extend_tr,minus,(extend_inj f).eq_iff,
    ← extend_zero f,(extend_inj f).eq_iff]

theorem centre_iff (Y : ComplexMat n) : central (diagonal d) (extendBy f Y) ↔
    central (diagonal (d ∘ ii f)) Y := by
  rw [incident_iff,incident_iff,incident,incident,norm_iff,transpose_sub,diagonal_transpose,
    extend_tr,transpose_sub,diagonal_transpose,norm_iff]

theorem on_both (c : central (diagonal d) X) (g : ∀ i, d i≠0) (t : proj f * X=X) :
    extendBy f (restrictTo f X)=X := by
  let P := proj f
  have j : P*std m ℂ=std m ℂ*P := by
    unfold P proj
    rw [Matrix.mul_assoc,stdSlot,← Matrix.mul_assoc,← slotStd,Matrix.mul_assoc]
  have b : P*diagonal d=diagonal d*P := by
    have k := congrArg Matrix.transpose (diag_slot f (d:=d))
    rw [transpose_mul,diagonal_transpose,transpose_mul,diagonal_transpose] at k
    unfold P proj
    rw [Matrix.mul_assoc,k,← Matrix.mul_assoc,← diag_slot,Matrix.mul_assoc]
  let H := (diagonal d-X)*Xᵀ
  have h : H*std m ℂ=std m ℂ*Hᵀ := by
    have a : (H*std m ℂ)ᵀ = -(H*std m ℂ) := by
      simpa only [H,skew,transpose_transpose] using (incident_iff.mp c).2.2
    rw [transpose_mul,std_transpose,Matrix.neg_mul,neg_inj] at a
    exact a.symm
  have v : P*H=H := by
    have e : P*Hᵀ=Hᵀ := by
      rw [show H=(diagonal d-X)*Xᵀ by rfl,transpose_mul,transpose_transpose,
        ← Matrix.mul_assoc,t]
    have z := congrArg (fun M => M*std m ℂ)
      (show P*H*std m ℂ=H*std m ℂ by rw [Matrix.mul_assoc,h,← Matrix.mul_assoc,j,
        Matrix.mul_assoc,e])
    simpa only [Matrix.mul_assoc,std_square,Matrix.mul_neg,Matrix.mul_one,neg_inj] using z
  have q : IsUnit (diagonal d) := by
    rw [Matrix.isUnit_iff_isUnit_det,det_diagonal,isUnit_iff_ne_zero,Finset.prod_ne_zero_iff]
    exact fun i _ => g i
  have x : P*Xᵀ=Xᵀ := by
    unfold H at v
    rw [← Matrix.mul_assoc,Matrix.mul_sub,t,b,Matrix.sub_mul,Matrix.sub_mul,sub_left_inj,
      Matrix.mul_assoc] at v
    exact q.mul_left_cancel v
  have l := congrArg Matrix.transpose x
  rw [transpose_mul,transpose_transpose,show Pᵀ=P from by simp [P,proj]] at l
  rw [extend_restrict,t,l]

end SP03.Series.Gauge.Plane
end

