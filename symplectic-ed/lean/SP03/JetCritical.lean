module
public import SP03.JetRetract
public import SP03.PrimeSystem

/-! Correct a Hahn approximation of the full square system. First retract
the matrix, then eliminate the symmetric normal residual by changing the data.
The estimates are uniform for inputs with poles. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix Retraction
set_option maxHeartbeats 2000000
variable {m : ℕ} {X Y U A : Mat m F} {q b : ℚ}

namespace CriticalCorrection

theorem low_of_double (h : low b (A+A)) : low b A := by
  intro i j t l
  have v := h i j t l
  rw [Matrix.add_apply,HahnSeries.coeff_add] at v
  exact add_self_eq_zero.mp v

theorem split_eqs (h : low b (PrimeLift.eqs U X)) :
    low b (defect X) ∧ low b (residual U X + (residual U X)ᵀ) := by
  change low b (defect X + (residual U X + (residual U X)ᵀ)) at h
  have t := h.tr
  rw [transpose_add,defect_tr,transpose_add,transpose_transpose] at t
  constructor
  · apply low_of_double
    convert h.sub t using 1
    abel
  · apply low_of_double
    convert h.add t using 1
    abel

theorem residual_change (x : low q X) (u : low q U) (y : low q Y)
    (d : low (q+b) (Y-X)) : low (2*q+b) (residual U Y-residual U X) := by
  have e : residual U Y-residual U X =
      (U-X)ᵀ*(Y-X)*std m F - (Y-X)ᵀ*Y*std m F := by
    simp only [residual,transpose_sub,Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [e]
  exact (((u.sub x).tr.mul d).right jlow).mono (by linarith) |>.sub
    ((d.tr.mul y).right jlow |>.mono (by linarith))

theorem residual_bound (hq : q ≤ 0) (x : low q X) (u : low 0 U) (y : low q Y)
    (d : low (q+b) (Y-X)) (h : low b (residual U X + (residual U X)ᵀ)) :
    low (2*q+b) (residual U Y + (residual U Y)ᵀ) := by
  have k := residual_change x (u.mono hq) y d
  have r := (k.add k.tr).add (h.mono (by linarith : 2*q+b ≤ b))
  rw [transpose_sub] at r
  convert r using 1
  abel

theorem adjust_identity (sp : Yᵀ * std m F * Y = std m F) (U H : Mat m F) :
    residual (U + std m F * Y * H) Y = residual U Y + Hᵀ := by
  rw [residual,residual,add_sub_right_comm,transpose_add,Matrix.add_mul,Matrix.add_mul,
    transpose_mul,transpose_mul,std_transpose,Matrix.mul_neg,Matrix.mul_neg,Matrix.neg_mul,
    Matrix.neg_mul,Matrix.mul_assoc Hᵀ,sp,Matrix.mul_assoc Hᵀ,std_square,Matrix.mul_neg,
    Matrix.mul_one,neg_neg]

theorem adjust (sp : Yᵀ * std m F * Y = std m F) (y : low q Y)
    (h : low b (residual U Y + (residual U Y)ᵀ)) :
    ∃ V, critical V Y ∧ low (q+b) (V-U) := by
  let H := ((2:F)⁻¹) • (residual U Y + (residual U Y)ᵀ)
  have t : Hᵀ=H := by
    rw [show H = ((2:F)⁻¹) • _ from rfl,transpose_smul,transpose_add,transpose_transpose,add_comm]
  have dbl : H+H=residual U Y + (residual U Y)ᵀ := twice _
  have k : low b H := low_of_double (by rw [dbl]; exact h)
  refine ⟨U + std m F * Y * (-H),polynomial_system.mpr ⟨sp,?_⟩,?_⟩
  · rw [skew,adjust_identity sp,transpose_neg,t,transpose_add,transpose_neg,t]
    linear_combination (norm := abel) -dbl
  · rw [add_sub_cancel_left]
    have l : low b (-H) := by simpa only [zero_sub] using (low_zero b).sub k
    exact (jlow.left y).mul l

end CriticalCorrection

open CriticalCorrection in
theorem correct_critical (hq : q ≤ 0) (hb : 0 < b) (hx : low q X) (hu : low 0 U)
    (e : low b (PrimeLift.eqs U X)) :
    ∃ Y V, critical V Y ∧ low (q+b) (Y-X) ∧ low (3*q+b) (V-U) := by
  obtain ⟨p,s⟩ := split_eqs e
  obtain ⟨Y,sp,d⟩ := retract hb hx p
  have y : low q Y := by
    simpa only [sub_add_cancel] using (d.mono (by linarith : q ≤ q+b)).add hx
  obtain ⟨V,c,v⟩ := adjust sp y (residual_bound hq hx hu y d s)
  exact ⟨Y,V,c,d,v.mono (by linarith)⟩

#print axioms correct_critical
end SP03.Series.Jet

