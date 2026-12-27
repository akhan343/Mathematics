module
public import RA18.SpinSharpScalars
public import RA18.SpinBlendMoment
@[expose] public section
/-! Young's inequality on each variance interval and a movable vector test. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin.Sharp
set_option maxHeartbeats 4000000

private lemma move (P : Op) (C : Mat) (hP : P.IsSymm) (hc : C.IsSymm)
    (hb : Bounds P C) (b : ℝ) :
    let v := mean C • bvec C - U C
    let u := usq C
    let m := mm C
    m*u*(xx C - 2*corr C) + (2*b-b^2)*xx C*u*(ell P C-m) +
      2*b*m*u*corr C - 2*b*mean C*(U C ⬝ᵥ P *ᵥ bvec C) ≤ v ⬝ᵥ P *ᵥ v := by
  rcases (usq_nn C).eq_or_lt with hu|hu
  · have hv := b_zero C hu.symm
    have hU : U C = 0 := dotProduct_self_eq_zero.mp (by rw [norm_U C hc, ← hu]; norm_num)
    simp [hv,hU,← hu]
  let v := ((1-b)*mean C) • bvec C - U C
  have h := one_bound P C hb v
  have he : v ⬝ᵥ bvec C = (1-b)*mean C * usq C - (U C ⬝ᵥ bvec C) := by
    simp only [v,sub_dotProduct,smul_dotProduct,smul_eq_mul,usq]
  rw [he] at h
  have e : (bvec C ⬝ᵥ P *ᵥ U C) = (U C ⬝ᵥ P *ᵥ bvec C) := by
    rw [dotProduct_mulVec,← mulVec_transpose,hP.eq,dotProduct_comm]
  apply le_of_mul_le_mul_left _ hu
  simp only [v,xx,mulVec_sub,mulVec_smul,dotProduct_sub,sub_dotProduct,
    dotProduct_smul,smul_dotProduct,smul_eq_mul,e,ell_eq] at h ⊢
  have f := congrArg (fun z => 2*(1-b)*mm C*usq C*z) (corr_eq C)
  linarith only [h,f,mul_nonneg hb.mlo (sq_nonneg (U C ⬝ᵥ bvec C))]

private lemma young (V d D : ℝ) (hV : 0 ≤ V) (h : d^2 ≤ V^2/30 * D) :
    -V*(1/4+2/135*D) ≤ 2/3*d := by
  rcases hV.eq_or_lt with hV | hV
  · rw [← hV] at h ⊢
    have : d = 0 := by nlinarith
    simp [this]
  apply le_of_mul_le_mul_left _ hV
  linarith only [h,sq_nonneg (d+V*(3/4))]

private lemma cross_lower (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (s k M : ℝ) (hm : var X ≤ M) :
    let x := xx C
    let y := usq C/6
    let L := ell (X-sqr E) C
    var X * (grad s k M x y L - slope s k x y - gradMixed s k y * corr C) ≤
      2/3*dot (left X) (right X C s k) := by
  have h := cs (left X) (right X C s k)
  rw [lhs_sq _ hx,rhs_sq _ _ hx hc,ell_eq] at h
  have hd : dot (left X) (right X C s k) ^ 2 ≤
      (var X)^2/30 * (M + remQ s k (corr C) (xx C) (usq C/6) (ell (X-sqr E) C)) := by
    unfold remQ
    have e := congrArg (fun z => (var X)^2*s^2*(2-4*k/7)*z) (corr_eq C)
    linarith only [h,e,mul_le_mul_of_nonneg_left hm (sq_nonneg (var X))]
  have he := young _ _ _ (var_nonneg X hx) hd
  simp only [grad,gradMixed,remQ] at he ⊢
  linarith only [he]

lemma harmonic (X : Op) (C : Mat) (s k b M : ℝ) (hs : 0 ≤ s)
    (hx : Normal X) (hc : C.IsSymm) (hb : Bounds (X - sqr E) C)
    (hm : var X ≤ M) :
    let P := X-sqr E
    let x := xx C
    let y := usq C/6
    let m := mm C
    let L := ell P C
    lower s k b M (var X) x y m L (enn P C) - linear s k b (var X) x y m * corr C -
      2*b*s^2*mean C*(U C ⬝ᵥ P *ᵥ bvec C) ≤ objective X C s := by
  have a := mul_le_mul_of_nonneg_left (move _ C (P_symm X hx) hc hb b) (sq_nonneg s)
  have b := mul_le_mul_of_nonneg_left (Blend.det_improved C hc) (pow_nonneg hs 3)
  have d := cross_lower X C hx hc s k M hm
  dsimp only at a b d ⊢
  rw [cross X C hx hc] at d
  simp only [objective,moment1 X C hx hc,moment2 X C hx hc,moment3 X hx,
    enn_eq,ell_eq,lower,linear,base,Blend.loss,Blend.tilt,loA,slope,c0,var] at d ⊢
  linarith only [a,b,d]

end RA18.Fourth.Spin.Sharp
