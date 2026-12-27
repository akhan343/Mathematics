module
public import RA18.Relaxed
public import RA18.QuadraticBernstein
@[expose] public section
/-! Increasing the quadratic coefficient by one fifth extends positivity
to normalized arguments through 18/19. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Quad

open Relax (rad between_zero_and shifted shifted_symm mixed mixed_sq)

/-- This linear combination adds one fifth of the degree-two term of any cubic. -/
def improve (f : ℝ → ℝ) (s : ℝ) :=
  f s + (f s + f (-s) - 2*f 0)/10

theorem scalar_pos (P : Op) (C : Mat) (h : Bounds P C) :
    let x := xx C
    let y := usq C / 6
    let m := mm C
    let L := ell P C
    let N := enn P C
    0 < altitude (18/19) x y m L N ∧
    rad (18/19) x y m L N < (altitude (18/19) x y m L N)^2 := by
  have hl := h.mlo.trans h.mle
  obtain ⟨l,hl₀,hl₁,hl'⟩ := between_zero_and _ _ hl h.lhi
  obtain ⟨p,hp₀,hp₁,hp'⟩ := between_zero_and _ _ h.mlo h.mle
  obtain ⟨n,hn₀,hn₁,hn'⟩ := between_zero_and (enn P C - (ell P C)^2)
    (ell P C * (3-ell P C)) (sub_nonneg.mpr h.nlo) (by linarith only [h.nhi])
  have he : (ell P C)^2 + ell P C * (3-ell P C) * n = enn P C := by linarith only [hn']
  have hv := cube_pos (xx C) p l n h.xlo h.xhi hp₀ hp₁ hl₀ hl₁ hn₀ hn₁
  simp only [objH,objD,← hl',← hp',h.ident,he,sub_pos] at hv
  exact hv

private lemma residual (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hu : 0 < usq C) (s : ℝ) :
    let P := X - sqr E
    let Y := shifted P C s
    let u := usq C
    let x := xx C
    let m := mm C
    u * (objective X C s + (9/5)*s^2*(x-u/6)^2) -
        u * altitude s x (u/6) m (ell P C) (enn P C) - mixed P C s =
      s^3*u*((x-u/6)^3-C.det^2) + (2/3)*(u*(P*Y*Y).trace -
        m*((Y *ᵥ bvec C) ⬝ᵥ (Y *ᵥ bvec C))) := by
  have hr := Relax.residual_identity X C h hC hu s
  simp only [altitude,Relax.altitude] at hr ⊢
  linear_combination hr

private lemma positive_nonzero (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hb : Bounds (X - sqr E) C) (hu : 0 < usq C) :
    0 < objective X C (18/19) + (9/5)*(18/19)^2*(xx C-usq C/6)^2 := by
  let P := X - sqr E
  let s : ℝ := 18/19
  let H := altitude s (xx C) (usq C/6) (mm C) (ell P C) (enn P C)
  have hs : 0 ≤ s := by norm_num [s]
  have hsc := scalar_pos P C hb
  have hm : (mixed P C s)^2 < (usq C * H)^2 := by
    rw [mul_pow]
    exact (mixed_sq P C hC hu s).trans_lt
      (mul_lt_mul_of_pos_left hsc.2 (sq_pos_of_pos hu))
  have hh : 0 < usq C * H := mul_pos hu hsc.1
  have hpos : 0 < usq C * H + mixed P C s := by
    by_contra! hneg
    have hle : usq C * H ≤ -(mixed P C s) := by linarith only [hneg]
    have ht := pow_le_pow_left₀ hh.le hle 2
    rw [neg_sq] at ht
    exact hm.not_ge ht
  have hres : 0 ≤ usq C * (objective X C s + (9/5)*s^2*(xx C-usq C/6)^2) -
      usq C * H - mixed P C s := by
    rw [show usq C * (objective X C s + (9/5)*s^2*(xx C-usq C/6)^2) -
      usq C * H - mixed P C s = _ from residual X C h hC hu s]
    exact add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hs _) hu.le)
      (sub_nonneg.mpr hb.det_le)) (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (hb.trace_le _ (shifted_symm X C h hC s))))
  have hf : 0 < usq C * (objective X C s + (9/5)*s^2*(xx C-usq C/6)^2) := by
    linarith only [hpos,hres]
  exact pos_of_mul_pos_right hf hu.le

private lemma positive_zero (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hb : Bounds (X - sqr E) C) (hu : usq C = 0) :
    0 < objective X C (18/19) + (9/5)*(18/19)^2*(xx C-usq C/6)^2 := by
  have hv : bvec C = 0 := dotProduct_self_eq_zero.mp hu
  have hU : U C = 0 := dotProduct_self_eq_zero.mp (by rw [norm_U C hC,hu]; norm_num)
  have hg : G C = 0 := by simp [G,hv,hU]
  have h₁ := (scalar_pos _ _ hb).1
  have h₂ := hb.trace_nn _ (square_symm X C h hC (18/19))
  have h₃ := hb.det_le
  simp only [altitude,height,H0,X0,mm,ell,enn,hu,div_zero,zero_div,mul_zero,zero_mul,add_zero,sub_zero] at h₁
  rw [complete_square X C h hC (18/19)]
  simp only [hu,hv,hU,hg,mulVec_zero,dotProduct_zero,zero_div,mul_zero,
    add_zero,sub_zero] at h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem positive_form (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hb : Bounds (X - sqr E) C) (hn : ∀ v : Vec, 0 ≤ v ⬝ᵥ (X - sqr E) *ᵥ v) :
    0 < improve (objective X C) (18/19) := by
  have hnn : 0 ≤ usq C := by
    rw [← hb.ident]
    exact mul_nonneg hb.mlo (sub_nonneg.mpr hb.xhi)
  have ha : 0 < objective X C (18/19) + (9/5)*(18/19)^2*(xx C-usq C/6)^2 := by
    rcases hnn.eq_or_lt with hu|hu
    · exact positive_zero X C h hC hb hu.symm
    · exact positive_nonzero X C h hC hb hu
  let W := mean C • bvec C - U C
  have he : improve (objective X C) (18/19) =
      objective X C (18/19) + (9/5)*(18/19)^2*(xx C-usq C/6)^2 +
      (1/5)*(18/19)^2*(W ⬝ᵥ (X - sqr E) *ᵥ W) := by
    simp only [improve,objective,moment1 X C h hC,W]
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg ha (mul_nonneg (by norm_num) (hn W))

theorem positive {ι : Type} [Fintype ι] (A : Frame ι 3) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (hs : ∑ i, d i = 1) (hb : Balanced A d)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 18/19) :
    0 < improve (objective (T A d) (R A d)) s := by
  let t := Real.sqrt (s / (18/19))
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht : t^2 = s / (18/19) := Real.sq_sqrt (by positivity)
  have ht1 : t ≤ 1 := by nlinarith only [ht,hs1]
  have h := positive_form (T A d) (t • R A d) (T_normal A d hb)
    (R_symm A d t) (scaled_bounds A d hd hs hb t ht0 ht1) (K_nonneg A d hd hb)
  simp only [improve,objective_scale,zero_mul,neg_mul,ht,
    show (18/19:ℝ) * (s / (18/19)) = s by ring] at h
  exact h

end RA18.Fourth.Quad

namespace RA18.Volume
open RA18.Fourth
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma improve_poly (A : Frame ι 3) (d : ι → ℝ) (x : ℝ) :
    Quad.improve (poly A d) x = poly A d x + (1/5)*x^2*coeff A d 1 := by
  norm_num [Quad.improve,poly,Finset.sum_range_succ]
  ring

/-- A cubic estimate with the quadratic term increased by one fifth.
Only the total mass on a support of the frame is needed. -/
theorem quadratic_base (law : Laws ι 3) (A : Frame ι 3) (d : ι → ℝ)
    (ha : isotropic A d) (hd : ∀ i, 0 < d i) (L : Finset ι)
    (hL : ∀ i, i ∉ L → A i = 0) (x : ℝ) (hx : 0 ≤ x)
    (hu : x * (∑ i ∈ L, d i) ≤ 18/19) :
    0 < poly A d x + (1/5)*x^2*coeff A d 1 := by
  let s := ∑ i ∈ L, d i
  let W : Frame L 3 := A.submatrix (fun i : L => i.val) id
  let p : L → ℝ := fun i => d i.val / s
  have hs : 0 < s := support_mass_pos A (iso_full _ _ ha) d hd L hL
  have hp (i : L) : 0 < p i := div_pos (hd _) hs
  have ht : ∑ i, p i = 1 := by
    unfold p
    rw [← sum_div,sum_coe_sort]
    exact div_self hs.ne'
  obtain ⟨B,_,hb⟩ := lewis W (restrict_full A (iso_full _ _ ha) L hL) p hp
  have h := Quad.positive (W*B) p hp ht hb (x*s) (mul_nonneg hx hs.le) hu
  have hz (i : ι) (hi : i ∉ L) : (A * B) i = 0 := by
    ext j
    simp [Matrix.mul_apply,show ∀ k, A i k = 0 from fun k => congrFun (hL i hi) k]
  have hT : T (A*B) d = s • T (W*B) p := by
    ext j k
    exact sum_restrict d L s hs (fun i => vv ((A*B) i) j) (fun i => vv ((A*B) i) k)
      (fun i hi => by simp [hz i hi,vv])
  have hR : R (A*B) d = s • R (W*B) p := by
    ext j k
    exact sum_restrict d L s hs (fun i => (A*B) i j) (fun i => (A*B) i k)
      (fun i hi => by simp [hz i hi])
  let f := objective (T (W*B) p) (R (W*B) p)
  have hp' (y : ℝ) : s^3 * f (y*s) = B.det^4 * poly A d y := by
    unfold f
    rw [← objective_mass,← hT,← hR,profile_position A d ha,
      profile_real law A d ha,Complex.ofReal_re]
  have hi : s^3 * Quad.improve f (x*s) = B.det^4 * Quad.improve (poly A d) x := by
    have hm := hp' (-x)
    have hz' := hp' 0
    rw [neg_mul] at hm
    rw [zero_mul] at hz'
    unfold Quad.improve
    linear_combination (11/10)*hp' x + (1/10)*hm - (1/5)*hz'
  have h' : 0 < s^3 * Quad.improve f (x*s) := mul_pos (pow_pos hs 3) h
  rw [hi,improve_poly] at h'
  exact pos_of_mul_pos_right h' (by positivity)

#print axioms quadratic_base
end RA18.Volume
