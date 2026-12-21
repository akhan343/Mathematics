module
public import SP03.PolarGram

/-! A necessary condition on the datum at an escaping branch with a rigid leading matrix. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Polar
open Matrix Gauge.Plane.Pole
variable {m : ℕ} {U X V : Mat m F} {D W P Q : ComplexMat m} {q g : ℚ}

theorem cubic (c : Family U X) (l : low q X) (n : q<0) :
    low q (X*Uᵀ*X-X*Xᵀ*X) := by
  have h := congrArg (fun A => X*A*std m F) c.right
  change X*((U-X)ᵀ*X*std m F)*std m F=X*(std m F*((U-X)ᵀ*X)ᵀ)*std m F at h
  rw [Matrix.mul_assoc X _ (std m F),Matrix.mul_assoc _ (std m F),std_square,
    Matrix.mul_neg,Matrix.mul_one,Matrix.mul_neg,transpose_mul,transpose_transpose,
    ← Matrix.mul_assoc X (std m F),← Matrix.mul_assoc (X*std m F),
    ← Matrix.mul_assoc X,transpose_sub,Matrix.mul_sub,Matrix.sub_mul] at h
  have t := (c.row.left ((c.bounded.mono n.le).sub l)).right jlow
  rw [← h] at t
  exact low_iff.mpr fun r p => neg_eq_zero.mp (show -(part r _)=0 from
    (show -(part r (X*Uᵀ*X-X*Xᵀ*X))=part r (-(X*Uᵀ*X-X*Xᵀ*X)) by
      ext i j; rfl).trans (low_iff.mp t _ p))

theorem necessary (c : Family U X) (l : low q X) (w : part q X=W) (n : q<0)
    (f : Full W) (z : W*Wᵀ=0) (a : Rigid W) :
    W*(part 0 U)ᵀ*W=0 := by
  have i := low_iff.mp c.col (q+q) (add_neg n n)
  rw [part_mul (l.tr.right jlow) l,right_part l.tr jlow,part_transpose,jpart,w] at i
  have b := gram_bound c l w n i f z a
  have j := kill_gram l w f i c.col b n
  have e := low_iff.mp (cubic c l n) (q+q) (by linarith)
  rw [part_sub,part_mul (l.right c.bounded.tr) l,right_part l c.bounded.tr,
    part_transpose,part_mul b l,w,j,sub_zero] at e
  exact e

theorem of_critical (h : critical U X) (b : low 0 U) : Family U X := by
  have v := transpose_branch h
  have s := v.1
  rw [Sp,transpose_transpose] at s
  refine ⟨b,by rw [show Xᵀ*std m F*X=std m F from h.1]; exact jlow,
    by rw [s]; exact jlow,balance_critical h,?_⟩
  simpa only [transpose_sub,transpose_transpose] using balance_critical v

theorem of_central {φ : F ≃+* ℂ} (h : central (φ.mapMatrix U) (φ.mapMatrix X))
    (b : low 0 U) : Family U X := by
  obtain ⟨s,g⟩ := laws h.1
  have y : side (φ.mapMatrix Uᵀ) (φ.mapMatrix Xᵀ) := h.2
  obtain ⟨t,k⟩ := laws y
  rw [transpose_transpose] at t
  rw [transpose_sub,transpose_transpose,transpose_transpose] at k
  have z : low 0 (0 : Mat m F) := low_iff.mpr fun _ _ => part_zero _
  exact ⟨b,s.symm ▸ z,t.symm ▸ z,g,k⟩

end SP03.Series.Polar
end
