module
public import SP03.FlowFreeScale
public import SP03.FlowFreeMatrix
public import SP03.FlowFreeBatch

/-! A passing finite test certifies a nonsingular critical point at the encoded diagonal. -/
@[expose] public section
noncomputable section
namespace SP03.FlowFree
open Matrix PrimeLift Triple.FourSplit.FlowOrbit
set_option maxHeartbeats 2500000

theorem residual (d x : ℕ) :
    valMat (lhs (datumC d) (center x)) =
      (2:ℂ)^288 • eqs (diagonal (data d)) (approx x) := by
  rw [lhs_ok,valMat,valMat,d_scaled,x_scaled,residual_scale]

theorem derivative (d x : ℕ) (u : Array ℕ) (l : Entry 4) :
    MatRep (loc l) (applyJac (datumC d) (center x) (columns u) - identityCols)
      ((2:ℂ)^176 • (PrimeLift.slope (diagonal (data d)) (approx x) (inverse u l) -
        single l.1 l.2 1)) := by
  have b : MatRep (loc l) (columns u) (table u l) := columns_at u l
  have a := applyJac_ok (datumC d) (center x) b
  rw [valMat,valMat,d_scaled,x_scaled,y_scaled,derivative_scale] at a
  rw [smul_sub]
  exact a.sub (identity_at l)

theorem norm_of_scale {n m p : ℕ} (v : n=m+p) {z : ℂ}
    (h : ‖(2:ℂ)^n * z‖ ≤ (2:ℝ)^m) : ‖z‖ ≤ 1/2^p := by
  rw [norm_mul,norm_pow,Complex.norm_ofNat,v,pow_add,mul_assoc] at h
  rw [le_div_iff₀' (by positivity)]
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<2^m)).mp (by rwa [mul_one])

theorem certify {d x : ℕ} (a : Checked d x) :
    ∃ W, Matching.Good (data d) W ∧
      ∀ i j, ‖W i j - approx x i j‖ ≤ 1 / 2^43 := by
  obtain ⟨u,r⟩ := a
  rw [verify] at r
  have f := Bool.and_eq_true_iff.mp r
  have hr (i j : Ix) : ‖eqs (diagonal (data d)) (approx x) i j‖ ≤ 1 / 2^110 := by
    have b := small_ok (each (each f.1 i) j)
    change ‖valMat (lhs (datumC d) (center x)) i j‖ ≤ _ at b
    rw [residual,Matrix.smul_apply,smul_eq_mul] at b
    exact norm_of_scale (by decide) b
  have h (l : Entry 4) (i j : Ix) :
      ‖(PrimeLift.slope (diagonal (data d)) (approx x) (inverse u l) -
        single l.1 l.2 (1:ℂ)) i j‖ ≤ 1 / 2^10 := by
    have b := (derivative d x u l i j).tiny (loc_lt l) (each (each f.2 i) j)
    rw [Matrix.smul_apply,smul_eq_mul] at b
    exact norm_of_scale (by decide) b
  obtain ⟨W,c,y,p⟩ := FlowFreeBound.realize _ _ _ hr (inverse_bound u) h
  exact ⟨W,⟨c,y⟩,p⟩

end SP03.FlowFree
end
