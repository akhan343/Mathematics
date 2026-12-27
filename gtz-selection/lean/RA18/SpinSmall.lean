module
public import RA18.SpinHarmonic
public import RA18.SpinMoment
@[expose] public section
/-! The small-variance branch. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin

lemma lower_estimate (X : Op) (C : Mat) (s k r : ℝ) (hs : 0 ≤ s) (hr : corr C ≤ r)
    (hx : Normal X) (hc : C.IsSymm) (hb : Bounds (X - sqr E) C) :
    let P := X - sqr E
    let x := xx C
    let y := usq C / 6
    loA s k r x y (mm C) (ell P C) (enn P C) +
      slope s k x y * var X + 2/3 * dot (left X) (right X C s k) ≤ objective X C s := by
  let P := X - sqr E
  have v := vec_bound P C hc hb
  have g := det_gain P C hc hb
  have m := mul_le_mul_of_nonneg_left hr (mul_nonneg hb.mlo (usq_nn C))
  have d := mul_le_mul_of_nonneg_left g (pow_nonneg hs 3)
  have h := mul_le_mul_of_nonneg_left v (sq_nonneg s)
  have m' := mul_le_mul_of_nonneg_left m (sq_nonneg s)
  dsimp only
  rw [cross X C hx hc]
  simp only [objective,moment1 X C hx hc,moment2 X C hx hc,moment3 X hx,
    enn_eq,ell_eq,loA,slope,c0,var]
  unfold P at h
  linarith only [d,h,m']

lemma lower_squared (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (s k r : ℝ) (hv : var X ≤ 13/4) (hr : (2-4*k/7)*corr C ≤ (2-4*k/7)*r) :
    let P := X - sqr E
    ((13/4) * (2/3)*dot (left X) (right X C s k))^2 ≤
      (var X)^2 * loQ s k r (xx C) (usq C/6) (ell P C) := by
  have h := cs (left X) (right X C s k)
  rw [lhs_sq _ hx,rhs_sq _ _ hx hc,ell_eq] at h
  have he : mean C * (U C ⬝ᵥ bvec C) = usq C * corr C := (corr_eq C).symm
  have hr' := mul_le_mul_of_nonneg_left hr
    (mul_nonneg (sq_nonneg (var X)) (mul_nonneg (sq_nonneg s) (usq_nn C)))
  have hv' := mul_le_mul_of_nonneg_left hv (sq_nonneg (var X))
  have h' := congrArg (fun t => (var X)^2*s^2*(2-4*k/7)*t) he
  simp only [loQ,remQ]
  linarith only [h,hr',hv',h']

private lemma positive_line (a b v d q : ℝ) (ha : 0 < a)
    (hh : 0 < a + (13/4)*b) (hq : q < (a+(13/4)*b)^2) (hv : 0 ≤ v) (hv' : v ≤ 13/4)
    (hd : ((13/4)*(2/3)*d)^2 ≤ v^2*q) :
    0 < a + b*v + 2/3*d := by
  rcases hv.eq_or_lt with hv|hv
  · rw [← hv] at hd ⊢
    have h0 : d = 0 := by nlinarith
    simpa [h0] using ha
  have ht := hd.trans_lt (mul_lt_mul_of_pos_left hq (sq_pos_of_pos hv))
  have hpos := mul_pos hv hh
  have h1 : 0 < v*(a+(13/4)*b) + (13/4)*(2/3)*d := by
    rw [← mul_pow] at ht
    by_contra! hn
    have h2 : v*(a+(13/4)*b) ≤ -((13/4)*(2/3)*d) := by linarith only [hn]
    have h3 := pow_le_pow_left₀ hpos.le h2 2
    rw [neg_sq] at h3
    exact ht.not_ge h3
  linarith only [h1,mul_le_mul_of_nonneg_right hv' ha.le]

lemma small (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (hb : Bounds (X - sqr E) C) (s k r t : ℝ) (hs : 0 ≤ s) (hv : var X ≤ 13/4)
    (hr : (2-4*k/7)*corr C ≤ (2-4*k/7)*r) (ht : corr C ≤ t)
    (hl : Lower s k r t (xx C) (usq C/6) (mm C)
          (ell (X - sqr E) C) (enn (X - sqr E) C)) : 0 < objective X C s := by
  have he := lower_estimate X C s k t hs ht hx hc hb
  have hd := lower_squared X C hx hc s k r hv hr
  exact lt_of_lt_of_le
    (positive_line _ _ _ _ _ hl.1 hl.2.1 hl.2.2 (var_nonneg _ hx) hv hd) he

end RA18.Fourth.Spin

