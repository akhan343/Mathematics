module
public import RA18.SpinWaveMoment
@[expose] public section
/-! Shifted operator square with a different Jordan direction. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin.Wave
open Relax (shifted shifted_symm Y1 Z1)
open Sharp (adj)
open Blend (tilt delta)
set_option maxHeartbeats 6000000

private lemma vv_mul (b : Vec) :
    vecMulVec b b *ᵥ b = (b ⬝ᵥ b) • b := by
  rw [vecMulVec_mulVec]
  ext i
  exact mul_comm _ _

private lemma shifted_trace (P Y : Op) (hP : P.IsSymm) (hY : Y.IsSymm) (b : Vec) (s : ℝ) :
    let V := Y - s • vecMulVec b b
    (P*V*V).trace = (P*Y*Y).trace - 2*s*((P *ᵥ b) ⬝ᵥ Y *ᵥ b) +
      s^2 * (b ⬝ᵥ b) * (b ⬝ᵥ P *ᵥ b) := by
  have h₁ : (P*Y*vecMulVec b b).trace = ((P *ᵥ b) ⬝ᵥ Y *ᵥ b) := by
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,← mulVec_mulVec,
      dotProduct_mulVec,← mulVec_transpose,hP.eq]
  have h₂ : (P*vecMulVec b b*Y).trace = ((P *ᵥ b) ⬝ᵥ Y *ᵥ b) := by
    rw [mul_vecMulVec,vecMulVec_mul,trace_vecMulVec,← mulVec_transpose,hY.eq]
  have h₃ : (P*vecMulVec b b*vecMulVec b b).trace = (b ⬝ᵥ b) * (b ⬝ᵥ P *ᵥ b) := by
    rw [mul_vecMulVec,trace_vecMulVec,← mulVec_mulVec,vv_mul,mulVec_smul,
      smul_dotProduct,smul_eq_mul,dotProduct_comm (P *ᵥ b)]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    trace_sub,trace_smul,smul_eq_mul,h₁,h₂,h₃]
  ring

private lemma trace_square (P V : Op) (t c : ℝ) :
    let Y := P + t • V - c • (1 : Op)
    (P*Y*Y).trace = (P*P*P).trace + 2*t*(P*P*V).trace - 2*c*(P*P).trace +
      t^2*(P*V*V).trace - 2*t*c*(P*V).trace + c^2*P.trace := by
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_sub,trace_smul,smul_eq_mul,
    trace_mul_cycle P V P]
  ring


private def raw (P : Op) (C : Mat) (s a g : ℝ) :=
  P + (3*s/2) • jordan (G (rescale C g)) - a • (1 : Op)
private def angle (P : Op) (C : Mat) (s a g : ℝ) :=
  raw P C s a g - s • vecMulVec (bvec C) (bvec C)
private def residual (P : Op) (C : Mat) (Y : Op) :=
  usq C * (P*Y*Y).trace - mm C * ((Y *ᵥ bvec C) ⬝ᵥ Y *ᵥ bvec C)

private lemma raw_symm (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (s a g : ℝ) : (raw (X-sqr E) C s a g).IsSymm :=
  ((P_symm X hx).add ((jordan_symm _ (rescale_symm C hc g)).smul _)).sub
    (isSymm_one.smul _)

private lemma raw_eval (P : Op) (C : Mat) (hc : C.IsSymm) (s a g : ℝ) :
    raw P C s a g *ᵥ bvec C = P *ᵥ bvec C +
      (3*s/2) • ((g*mean C) • U C + (usq C/3) • bvec C) - a • bvec C := by
  have h := G_on_bvec _ (rescale_symm C hc g)
  rw [rescale_b,rescale_mean,rescale_U,rescale_u] at h
  rw [raw,sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,h]

private lemma raw_trace (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm) (s a g : ℝ) :
    let P := X-sqr E
    let Z := raw P C s a g
    let F := (g*mean C) • bvec C + (2:ℝ) • U C
    (P*Z*Z).trace = (P*P*P).trace + 3*s*(P*P*jordan (G C)).trace +
      (3/2)*(g-1)*cost P C s - 2*a*(P*P).trace +
      (3*s/2)^2*((F ⬝ᵥ F)/2 + (F ⬝ᵥ P *ᵥ F)/6) + a^2*P.trace := by
  have ht := tr_jordan X _ hx (g_symm _ (rescale_symm C hc g))
    (g_trace _ (rescale_symm C hc g))
  have hs := tr_jordan_sq X _ hx (g_symm _ (rescale_symm C hc g))
    (g_trace _ (rescale_symm C hc g))
  dsimp only [raw]
  rw [trace_square,ht,hs,rescale_J]
  simp only [G,rescale_mean,rescale_b,rescale_U,Matrix.mul_add,Matrix.mul_smul,
    trace_add,trace_smul,smul_eq_mul,cost]
  ring

private lemma angle_eq (P : Op) (C : Mat) (s a : ℝ) :
    shifted P C s - a • (1:Op) = angle P C s (c0 s (xx C) (usq C/6)+a) 1 := by
  simp only [angle,raw,shifted,squareOp,rescale_J,sub_self,zero_mul,zero_smul,
    add_zero,add_smul]
  abel

def correction (P : Op) (C : Mat) (s a h : ℝ) :=
  let y := usq C/6
  let Y := varyY s h y (mm C)
  let Z := varyZ s h a (xx C) y (mm C)
  mean C * (U C ⬝ᵥ (Y • (P *ᵥ bvec C) + Z • bvec C))

private lemma variation (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm) (s a h : ℝ) :
    let P := X-sqr E
    let t := c0 s (xx C) (usq C/6)+a
    let u := usq C
    let Y := angle P C s t (1+h)
    let Z := angle P C s t 1
    (2/3)*(residual P C Y - residual P C Z) =
      u*h*cost P C s - u*adjust s h (xx C) (u/6) (mm C) (ell P C) -
      correction P C s a h := by
  let P := X-sqr E
  have t (g a : ℝ) := shifted_trace P _ (P_symm X hx) (raw_symm X C hx hc s a g)
    (bvec C) s
  have v : (bvec C ⬝ᵥ P *ᵥ U C) = (U C ⬝ᵥ P *ᵥ bvec C) := by
    rw [dotProduct_mulVec,← mulVec_transpose,(P_symm X hx).eq,dotProduct_comm]
  have e := dotProduct_comm (P *ᵥ bvec C) (U C)
  have f := dotProduct_comm (P *ᵥ bvec C) (bvec C)
  simp only [P] at t v e f
  simp only [residual,angle,t,raw_trace X C hx hc,sub_mulVec (raw _ _ _ _ _),smul_mulVec,vv_mul,
    raw_eval _ C hc,correction,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,
    sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    v,e,f,dotProduct_comm (bvec C) (U C),ell_eq,norm_U C hc,
    show bvec C ⬝ᵥ bvec C = usq C from rfl,adjust,varyY,varyZ,xx]
  ring

lemma shift_lower (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (hb : Bounds (X-sqr E) C) (s a h : ℝ) (hs : 0 ≤ s) :
    let P := X-sqr E
    let x := xx C
    let y := usq C/6
    let m := mm C
    adj s a (var X) x y m (ell P C) (enn P C) + adjust s h x y m (ell P C) +
      (mixed P C s a + correction P C s a h) / usq C -
      tilt s x y*corr C ≤ objective X C s + h*cost P C s := by
  let P := X-sqr E
  have hd := mul_le_mul_of_nonneg_left (Blend.det_improved C hc) (pow_nonneg hs 3)
  dsimp only [adj,tilt]
  rcases (usq_nn C).eq_or_lt with hu|hu
  · have hr := zero_identity X C hx hc s a (delta (xx C) (usq C/6)) hu.symm
    have ht := hb.trace_nn _
      ((shifted_symm X C hx hc s).sub (isSymm_one.smul a))
    have hv : cost (X-sqr E) C s = 0 := by
      have hz : jordan (bvec C) = 0 := by
        ext i j
        simp [jordan,b_zero C hu.symm]
      simp [cost,hz]
    simp only [hv,adjust,← hu,div_zero,mul_zero] at hr ht hd ⊢
    linarith only [hr,ht,hd]
  let t := c0 s (xx C) (usq C/6)+a
  have hy : (angle P C s t (1+h)).IsSymm := by
    have he : (vecMulVec (bvec C) (bvec C)).IsSymm := transpose_vecMulVec _ _
    exact (raw_symm X C hx hc s t (1+h)).sub (he.smul _)
  have hr := identity X C hx hc s a (delta (xx C) (usq C/6)) hu
  dsimp only at hr
  rw [angle_eq] at hr
  have ht := hb.trace_le _ hy
  have hv := variation X C hx hc s a h
  dsimp only [P,t,residual] at hr ht hv
  apply le_of_mul_le_mul_left _ hu
  rw [mul_sub,mul_add,mul_div_cancel₀ _ hu.ne']
  linarith only [hr,ht,hv,mul_le_mul_of_nonneg_left hd hu.le]

end RA18.Fourth.Spin.Wave
