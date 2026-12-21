module
public import SP03.ThreeFinite
public import SP03.Blocks

/-! Reduction of integral ED solutions, and injectivity over a simple residual solution. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}


theorem reduce_ed (h : critical U Z) (b : low 0 U) (l : low 0 Z) :
    critical (Series.part 0 U) (Series.part 0 Z) := by
  rw [polynomial_system]
  constructor
  · have w := congrArg (Series.part 0) (show Zᵀ*std m F*Z=std m F from h.1)
    rwa [right_part (l.tr.right jlow) l,right_part l.tr jlow,jpart,part_transpose] at w
  have k := lead_bal (balance_critical h) ((b.sub l).tr.right l)
  rw [right_part (b.sub l).tr l,part_transpose,part_sub] at k
  exact (bal_skew _).mpr k

theorem lead_difference (h : critical U Z) (g : critical U V)
    (b : low 0 U) (l : low 0 Z) (v : low 0 V) (c : Series.part 0 Z=Series.part 0 V)
    (w : low q (Z-V)) :
    linOp (Series.part 0 U) (Series.part 0 V) (Series.part q (Z-V))=0 := by
  have a : (Z-V)ᵀ*std m F*Z + Vᵀ*std m F*(Z-V)=0 := by
    rw [transpose_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,
      show Zᵀ*std m F*Z=std m F from h.1,show Vᵀ*std m F*V=std m F from g.1]
    abel
  have u := congrArg (Series.part q) a
  rw [Series.part_add,right_part (w.tr.right jlow) l,right_part w.tr jlow,
    left_part (v.tr.right jlow) w,right_part v.tr jlow,part_transpose,part_transpose,
    c,jpart,part_zero] at u
  have r : residual U Z - residual U V=(U-V)ᵀ*(Z-V)*std m F-(Z-V)ᵀ*Z*std m F := by
    simp only [residual,transpose_sub,Matrix.mul_sub,Matrix.sub_mul]
    abel
  have e : skew (residual U Z-residual U V) := by
    rw [skew,transpose_sub,show _=_ from (polynomial_system.mp h).2,
      show _=_ from (polynomial_system.mp g).2]; abel
  have p := congrArg (Series.part q) (show _ = _ from e)
  rw [r,part_transpose,part_neg,part_sub,right_part ((b.sub v).tr.left w) jlow,
    right_part (w.tr.right l) jlow,right_part w.tr l,left_part (b.sub v).tr w,
    jpart,part_transpose,part_transpose,part_sub,c] at p
  change linMat _ _ _ = 0
  rw [linMat,altPart,u,zero_add,symPart,normalPart,p,add_neg_cancel]

theorem same_residue (h : critical U Z) (g : critical U V)
    (b : low 0 U) (l : low 0 Z) (v : low 0 V) (c : Series.part 0 Z=Series.part 0 V)
    (j : Function.Injective (linOp (Series.part 0 U) (Series.part 0 V))) : Z=V := by
  by_contra t
  obtain ⟨q,w,n⟩ := leading (sub_ne_zero.mpr t)
  exact n (j ((lead_difference h g b l v c w).trans (map_zero _).symm))

end Pole

end SP03.Series.Gauge.Plane
end

