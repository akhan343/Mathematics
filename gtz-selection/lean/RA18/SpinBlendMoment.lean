module
public import RA18.SpinBlendScalars
public import RA18.SpinSmall
@[expose] public section
/-! Traceless variance and a linear lower bound in the mixed cubic. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin.Blend
set_option maxHeartbeats 3500000

private lemma op_cs (P : Op) (v : Vec) :
    (v ⬝ᵥ P *ᵥ v)^2 ≤ (v ⬝ᵥ v)^2 * ∑ i, ∑ j, (P i j)^2 := by
  have a : (v ⬝ᵥ P *ᵥ v)^2 ≤ (v ⬝ᵥ v) * ((P *ᵥ v) ⬝ᵥ P *ᵥ v) := by
    simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ v (P *ᵥ v)
  have b : ((P *ᵥ v) ⬝ᵥ P *ᵥ v) ≤ (v ⬝ᵥ v) * ∑ i, ∑ j, (P i j)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    change (P i ⬝ᵥ v) * (P i ⬝ᵥ v) ≤ _
    rw [dotProduct_comm (P i)]
    simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ v (P i)
  rw [sq (v ⬝ᵥ v),mul_assoc]
  exact a.trans (mul_le_mul_of_nonneg_left b (sum_nonneg fun _ _ => mul_self_nonneg _))

lemma var_lower (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm) (hu : 0 < usq C) :
    (ell (X - sqr E) C - 6/5)^2 ≤ var X := by
  let W := XForm (3/5) (3/5) (3/5) 0 0 0 0 0 0
  have he : var X = ∑ i, ∑ j, ((X-W) i j)^2 := by
    unfold W
    obtain ⟨a,b,c,d,e,f,g,h,i,rfl⟩ := hx.exists_form
    simp [var,Fintype.sum_prod_type,Fin.sum_univ_three,XForm,ixnum,
      E,flat,sqr,trace,Matrix.mul_apply,Matrix.one_apply]
    ring
  have hi : (bvec C ⬝ᵥ (W - sqr E) *ᵥ bvec C) = usq C*(6/5) := by
    obtain ⟨a,b,c,d,e,f,rfl⟩ := exists_cform hc
    simp [W,Fintype.sum_prod_type,Fin.sum_univ_three,XForm,ixnum,E,flat,sqr,
      trace,CForm,Matrix.one_apply,mulVec,dotProduct,usq,bvec,dev,mean]
    ring
  have h := op_cs (X-W) (bvec C)
  rw [← he,show X-W = (X-sqr E) - (W-sqr E) by abel,sub_mulVec,dotProduct_sub,
      ell_eq,hi,← mul_sub,mul_pow,show bvec C ⬝ᵥ bvec C = usq C from rfl] at h
  exact le_of_mul_le_mul_left h (sq_pos_of_pos hu)

lemma det_improved (C : Mat) (hc : C.IsSymm) :
    let x := xx C
    let y := usq C/6
    delta x y - 4*y*(x-3*y)*corr C ≤ (x-y)^3-C.det^2 := by
  dsimp only
  rw [det_expansion C hc]
  unfold delta xx
  linear_combination (1/9)*(cubic_sq C hc) -
    (2/3*((mean C)^2-3*(usq C/6)))*(corr_eq C)

private lemma young (V d D v : ℝ) (hV : 0 ≤ V) (hv : 0 < v)
    (h : d^2 ≤ V^2/30 * D) : -V*(v+D/(30*v))/3 ≤ 2/3*d := by
  rcases hV.eq_or_lt with hV | hV
  · rw [← hV] at h ⊢
    have : d = 0 := by nlinarith
    simp [this]
  field_simp
  apply le_of_mul_le_mul_left _ hV
  linarith only [h,sq_nonneg (d+V*v)]

private lemma cross_lower (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (s v : ℝ) (hv : 0 < v) (hm : var X ≤ endV (usq C/6)) :
    let x := xx C
    let y := usq C/6
    let L := ell (X-sqr E) C
    var X * (lowerSlope s v x y L - slope s (7/2) x y) ≤
      2/3*dot (left X) (right X C s (7/2)) := by
  have h := cs (left X) (right X C s (7/2))
  rw [lhs_sq _ hx,rhs_sq _ _ hx hc,ell_eq] at h
  have hd : dot (left X) (right X C s (7/2)) ^ 2 ≤
      (var X)^2/30 * (endV (usq C/6) +
        remQ s (7/2) 0 (xx C) (usq C/6) (ell (X-sqr E) C)) := by
    unfold remQ
    linarith only [h,mul_le_mul_of_nonneg_left hm (sq_nonneg (var X))]
  dsimp only [lowerSlope]
  linarith only [young _ _ _ v (var_nonneg X hx) hv hd]

lemma harmonic (X : Op) (C : Mat) (s v : ℝ) (hs : 0 ≤ s) (hv : 0 < v)
    (hx : Normal X) (hc : C.IsSymm) (hb : Bounds (X - sqr E) C)
    (hm : var X ≤ endV (usq C/6)) :
    let P := X-sqr E
    let x := xx C
    let y := usq C/6
    let m := mm C
    let L := ell P C
    mainA s x y m L (enn P C) - loss s x y m * corr C +
      lowerSlope s v x y L * var X ≤ objective X C s := by
  have a := mul_le_mul_of_nonneg_left (vec_bound _ C hc hb) (sq_nonneg s)
  have b := mul_le_mul_of_nonneg_left (det_improved C hc) (pow_nonneg hs 3)
  have d := cross_lower X C hx hc s v hv hm
  dsimp only at a b d ⊢
  rw [cross X C hx hc] at d
  simp only [objective,moment1 X C hx hc,moment2 X C hx hc,moment3 X hx,
    enn_eq,ell_eq,mainA,loss,tilt,loA,slope,c0,var] at d ⊢
  linarith only [a,b,d]

end RA18.Fourth.Spin.Blend

