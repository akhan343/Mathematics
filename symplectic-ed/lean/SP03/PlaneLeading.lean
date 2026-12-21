module
public import SP03.PlaneVelocity
public import SP03.PlaneDiagonal

/-! Leading equations at a pole. The skew part of each linear data term anticommutes with the form. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}


def Balance {L : Type} [Field L] (G : Mat m L) := G*std m L=std m L*Gᵀ
def Orth {L : Type} [Field L] (D Y : Mat m L) :=
  Balance (Dᵀ*Y - Yᵀ*D)

theorem bal_skew {L : Type} [Field L] (G : Mat m L) :
    skew (G*std m L) ↔ Balance G := by
  rw [skew,transpose_mul,std_transpose,Matrix.neg_mul,neg_inj,eq_comm]; rfl

theorem laws (h : side (f.mapMatrix U) (f.mapMatrix Z)) :
    Zᵀ*std m F*Z=0 ∧ Balance ((U-Z)ᵀ*Z) := by
  have s : f.mapMatrix (std m F)=std m ℂ := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [std_blocks,Matrix.one_apply,apply_ite f]
  have t (X : Mat m F) : f.mapMatrix Xᵀ=(f.mapMatrix X)ᵀ := rfl
  rw [central_side_eq] at h
  rw [← bal_skew]
  unfold skew
  constructor
  · apply f.mapMatrix.injective
    simpa only [map_mul,map_zero,s,t] using h.1
  · apply f.mapMatrix.injective
    simpa only [map_mul,map_sub,map_neg,s,t,residual] using (show _ = _ from h.2)

theorem orth (g : Balance ((U-Z)ᵀ*Z)) : Orth U Z := by
  let Y := (U-Z)ᵀ*Z
  have j := std_square (m:=m) (F:=F)
  have b : Y*std m F=std m F*Yᵀ := g
  have t : Yᵀ*std m F=std m F*Y := by
    calc
      _ = -(std m F * ((std m F*Yᵀ)*std m F)) := by
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,j,Matrix.neg_mul,Matrix.one_mul,
          Matrix.neg_mul,neg_neg]
      _ = _ := by rw [← b,Matrix.mul_assoc Y,j,Matrix.mul_neg,Matrix.mul_one,
        Matrix.mul_neg,neg_neg]
  have r : Uᵀ*Z-Zᵀ*U=Y-Yᵀ := by
    simp only [Y,transpose_mul,transpose_transpose,transpose_sub,Matrix.sub_mul]
    abel
  rw [Orth,r,Balance,transpose_sub,transpose_transpose,Matrix.sub_mul,Matrix.mul_sub,b,t]

theorem lead_bal (h : Balance V) (l : low p V) : Balance (Series.part p V) := by
  have t := congrArg (Series.part p) h
  rwa [right_part l jlow,left_part jlow l.tr,jpart,part_transpose] at t

theorem lead_orth (h : side (f.mapMatrix U) (f.mapMatrix Z))
    (b : low 0 U) (l : low q Z) : Orth (Series.part 0 U) (Series.part q Z) := by
  have k := lead_bal (orth (laws h).2) ((b.tr.left l).sub (l.tr.right b))
  rwa [part_sub,left_part b.tr l,right_part l.tr b,part_transpose,part_transpose] at k

theorem leading_side (h : side (f.mapMatrix U) (f.mapMatrix Z))
    (b : low 0 U) (l : low q Z) (n : q < 0) :
    side 0 (Series.part q Z) := by
  obtain ⟨i,c⟩ := laws h
  have k := lead_bal c (((b.mono n.le).sub l).tr.mul l)
  rw [part_mul ((b.mono n.le).sub l).tr l,part_transpose,part_sub,low_iff.mp b _ n] at k
  have r := congrArg (Series.part (q+q)) i
  rw [part_mul (l.tr.right jlow) l,right_part l.tr jlow,jpart,part_transpose,part_zero] at r
  rw [central_side_eq]
  exact ⟨r,(bal_skew _).mpr k⟩

end Pole

end SP03.Series.Gauge.Plane
end

