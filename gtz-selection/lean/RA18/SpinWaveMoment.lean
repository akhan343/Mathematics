module
public import RA18.SpinWaveScalars
public import RA18.SpinBlendMoment
public import RA18.SpinLarge
@[expose] public section
/-! Vary the Jordan direction on the harmonic side. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin.Wave
open Sharp (adj base)
open Blend (tilt delta loss)
set_option maxHeartbeats 4500000

def rescale (C : Mat) (g : ℝ) := C + ((g-1)*mean C) • (1 : Mat)

lemma rescale_symm (C : Mat) (hc : C.IsSymm) (g : ℝ) : (rescale C g).IsSymm :=
  hc.add (isSymm_one.smul _)

lemma rescale_mean (C : Mat) (g : ℝ) : mean (rescale C g) = g*mean C := by
  simp [mean,rescale]
  ring

lemma rescale_dev (C : Mat) (g : ℝ) : dev (rescale C g) = dev C := by
  unfold dev
  rw [rescale_mean]
  ext i j
  simp only [rescale,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

lemma rescale_b (C : Mat) (g : ℝ) : bvec (rescale C g) = bvec C := by
  rw [bvec,rescale_dev]
  rfl

lemma rescale_u (C : Mat) (g : ℝ) : usq (rescale C g) = usq C := by
  rw [usq,rescale_b]
  rfl

lemma rescale_U (C : Mat) (g : ℝ) : U (rescale C g) = U C := by
  rw [U,rescale_dev,rescale_u]
  rfl

lemma rescale_J (C : Mat) (g : ℝ) : jordan (G (rescale C g)) =
    jordan (G C) + ((g-1)*mean C) • jordan (bvec C) := by
  ext i j
  simp only [jordan,G,rescale_mean,rescale_b,rescale_U,of_apply,
    Pi.add_apply,Pi.smul_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  split_ifs <;> ring

def cost (P : Op) (C : Mat) (s : ℝ) :=
  2*s*mean C*(P*P*jordan (bvec C)).trace

def rho (s b x y m : ℝ) := loss s x y m - 2*b*s^2*m*(6*y)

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

private lemma young (V d D e : ℝ) (hV : 0 ≤ V) (he : 0 < e)
    (h : d^2 ≤ V^2/30 * D) :
    -V*(e/3+D/(90*e)) ≤ 2/3*d := by
  rcases hV.eq_or_lt with hV | hV
  · rw [← hV] at h ⊢
    have : d = 0 := by nlinarith
    simp [this]
  field_simp
  apply le_of_mul_le_mul_left _ hV
  linarith only [h,sq_nonneg (d+V*e)]

private lemma cross_lower (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (s g M e : ℝ) (hm : var X ≤ M) (he : 0 < e) :
    let x := xx C
    let y := usq C/6
    let L := ell (X-sqr E) C
    (-var X) * (e/3 + (M+remQ s (7/2) 0 (g^2*x) y L)/(90*e)) ≤
      2/3*dot (left X) (right X (rescale C g) s (7/2)) := by
  apply young _ _ _ _ (var_nonneg X hx) he
  have h := cs (left X) (right X (rescale C g) s (7/2))
  rw [lhs_sq _ hx,rhs_sq _ _ hx (rescale_symm C hc g),rescale_b,rescale_u,ell_eq] at h
  simp only [remQ,xx,rescale_mean] at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_left hm (sq_nonneg (var X))]

lemma harmonic (X : Op) (C : Mat) (s g b M e : ℝ) (hs : 0 ≤ s)
    (hx : Normal X) (hc : C.IsSymm) (hb : Bounds (X - sqr E) C)
    (hm : var X ≤ M) (he : 0 < e) :
    let P := X-sqr E
    let x := xx C
    let y := usq C/6
    let m := mm C
    let L := ell P C
    lower s g b e M (var X) x y m L (enn P C) - rho s b x y m * corr C -
      2*b*s^2*mean C*(U C ⬝ᵥ P *ᵥ bvec C) ≤ objective X C s + (g-1)*cost P C s := by
  have a := mul_le_mul_of_nonneg_left (move _ C (P_symm X hx) hc hb b) (sq_nonneg s)
  have h := mul_le_mul_of_nonneg_left (Blend.det_improved C hc) (pow_nonneg hs 3)
  have d := cross_lower X C hx hc s g M e hm he
  dsimp only at a h d ⊢
  rw [cross X _ hx (rescale_symm C hc g),rescale_b,rescale_u,rescale_J] at d
  simp only [objective,moment1 X C hx hc,moment2 X C hx hc,moment3 X hx,
    enn_eq,ell_eq,lower,rho,base,Blend.loss,Blend.tilt,loA,slope,c0,var,cost,Matrix.mul_add,
    Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul] at d ⊢
  linarith only [a,h,d]

end RA18.Fourth.Spin.Wave
