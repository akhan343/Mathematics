module
public import FR09.Regular
import Mathlib.Tactic

/-! Regular base points for the bounded-weight equations. -/
@[expose] public section
noncomputable section
namespace FR09.Reg

private theorem det_pos {L z r Z R : ℝ} (hL : 3 ≤ L) (hz : 0 < z)
    (hZ : 0 < Z) (hr : 0 < r) (hR : R < 0) (hz2 : 3/4 ≤ z^2)
    (hz1 : z ≤ 1) (hZ1 : Z ≤ 1) (he : L*z*r + Z*R = 0) :
    0 < r^3*(1+z^2)*Z^3*(2*Z^2-1) - R^3*(1+Z^2)*z^3*(2*z^2-1) := by
  have ha : 4/5 ≤ z := by nlinarith
  have hb : 2*r ≤ -R := by
    have hc : 2 ≤ L*z := by nlinarith
    nlinarith
  have hc : (1+z^2)*Z^3 ≤ 2 := by
    have : Z^3 ≤ 1 := pow_le_one₀ hZ.le hZ1
    nlinarith [show 0 ≤ Z^3 by positivity]
  have hd : -2*r^3 ≤ r^3*(1+z^2)*Z^3*(2*Z^2-1) := by
    rw [mul_assoc (r^3), mul_assoc (r^3), mul_comm (-2 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [show 0 ≤ (1+z^2)*Z^3*Z^2 by positivity]
  have hf : (2*r)^3*1*(4/5)^3*(1/2) ≤ (-R)^3*(1+Z^2)*z^3*(2*z^2-1) := by
    have hn : 0 < -R := neg_pos.mpr hR
    gcongr <;> nlinarith
  linarith [show 0 < r^3 by positivity]

private theorem two_levels {L δ : ℝ} (hL : 3 ≤ L) (hd : 0 < δ) :
    ∃ x y : ℝ, 0 < x ∧ x ≤ 1/4 ∧ 0 < y ∧ y < 1 ∧
      L^2*x*(1-x) = y*(1-y) ∧
      L*x^2*(1-y) + y^2*(1-x) = δ^2*(L+1)*(1-x)*(1-y) := by
  have hl : 0 < L := by linarith
  let x : ℝ → ℝ := fun y => (1-Real.sqrt (1-4*y*(1-y)/L^2))/2
  let f : ℝ → ℝ := fun y =>
    L*(x y)^2*(1-y)+y^2*(1-x y)-δ^2*(L+1)*(1-x y)*(1-y)
  have hf : Continuous f := by unfold f x; fun_prop
  have h0 : f 0 < 0 := by
    simp [f,x]
    positivity
  have h1 : 0 < f 1 := by simp [f,x]
  obtain ⟨y,hy,hfy⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    hf.continuousOn (show (0:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨h0.le,h1.le⟩)
  have hy0 : 0 < y := hy.1.lt_of_ne (by rintro rfl; linarith)
  have hy1 : y < 1 := hy.2.lt_of_ne (by rintro rfl; linarith)
  have hq : 0 < 4*y*(1-y)/L^2 := by
    have : 0 < 1-y := by linarith
    positivity
  have hb : 4*y*(1-y)/L^2 ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < L^2)).mpr
    nlinarith [sq_nonneg (y-1/2)]
  let w := Real.sqrt (1-4*y*(1-y)/L^2)
  have hw : w^2 = 1-4*y*(1-y)/L^2 := Real.sq_sqrt (by linarith)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw1 : w < 1 := by nlinarith
  have hw2 : 1/2 ≤ w := by nlinarith
  refine ⟨x y, y, ?_, ?_, hy0, hy1, ?_, sub_eq_zero.mp hfy⟩
  · change 0 < (1-w)/2
    linarith
  · change (1-w)/2 ≤ 1/4
    linarith
  · change L^2*((1-w)/2)*(1-(1-w)/2) = _
    field_simp at hw
    nlinarith

theorem regular_radius {L δ : ℝ} (hL : 3 ≤ L) (hd : 0 ≤ δ) :
    ∃ z r Z R : ℝ, 0 < z ∧ 0 < Z ∧ 0 < r ∧ R < 0 ∧
      z^2 + δ*r^2 = 1 ∧ Z^2 + δ*R^2 = 1 ∧ L*z*r + Z*R = 0 ∧
      L*(r^2/z)^2+(R^2/Z)^2 = L+1 ∧
      0 < r^3*(1+z^2)*Z^3*(2*Z^2-1) - R^3*(1+Z^2)*z^3*(2*z^2-1) := by
  have hl : 0 < L := by linarith
  rcases hd.eq_or_lt with h|h
  · subst δ
    obtain ⟨r,hr,he⟩ := Quartic.radius (g := (1,1)) hl (by norm_num)
    simp [Quartic.coeff] at he
    have hR : -(L*r) < 0 := by simpa using mul_pos hl hr
    refine ⟨1,r,1,-(L*r),one_pos,one_pos,hr,hR,by simp,by simp,by ring,?_,
      det_pos hL one_pos one_pos hr hR (by norm_num) le_rfl le_rfl (by ring)⟩
    linear_combination he
  obtain ⟨x,y,hx,hx',hy,hy',hxy,he⟩ := two_levels hL h
  have h1 : 0 < 1-x := by linarith
  have h2 : 0 < 1-y := by linarith
  let z := √(1-x)
  let Z := √(1-y)
  let r := √(x/δ)
  let R := -√(y/δ)
  have hz : 0 < z := Real.sqrt_pos.mpr h1
  have hZ : 0 < Z := Real.sqrt_pos.mpr h2
  have hr : 0 < r := by unfold r; positivity
  have hR : R < 0 := by unfold R; exact neg_neg_of_pos (by positivity)
  have hz2 : z^2 = 1-x := Real.sq_sqrt h1.le
  have hZ2 : Z^2 = 1-y := Real.sq_sqrt h2.le
  have hr2 : r^2 = x/δ := Real.sq_sqrt (by positivity)
  have hR2 : R^2 = y/δ := by unfold R; rw [neg_sq,Real.sq_sqrt (by positivity)]
  have hbal : L*z*r + Z*R = 0 := by
    have hs : (L*z*r)^2 = (-Z*R)^2 := by
      rw [mul_pow,mul_pow,mul_pow,neg_sq,hz2,hZ2,hr2,hR2]
      field_simp
      linarith
    have ht := (sq_eq_sq₀ (show 0 ≤ L*z*r by positivity)
      (mul_nonneg_of_nonpos_of_nonpos (by linarith : -Z ≤ 0) hR.le)).mp hs
    linarith
  refine ⟨z,r,Z,R,hz,hZ,hr,hR,?_,?_,hbal,?_,
    det_pos hL hz hZ hr hR (by linarith) (by nlinarith) (by nlinarith) hbal⟩
  · rw [hz2,hr2,mul_div_cancel₀ _ h.ne']
    ring
  · rw [hZ2,hR2,mul_div_cancel₀ _ h.ne']
    ring
  · rw [div_pow,div_pow,hr2,hR2,hz2,hZ2]
    field_simp
    linarith

end FR09.Reg
