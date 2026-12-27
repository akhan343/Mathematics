module
public import RA18.Relaxed
public import RA18.SpinHarmonic
public import RA18.SpinMoment
@[expose] public section
/-! Strengthening the shifted operator estimate by a scalar shift. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin
open Relax (shifted shifted_symm Y1 Z1)

def mixed (P : Op) (C : Mat) (s h : ℝ) :=
  let Y := Y1 s (usq C / 6) (mm C)
  let Z := upZ s h (xx C) (usq C / 6) (mm C)
  mean C * (U C ⬝ᵥ (Y • (P *ᵥ bvec C) + Z • bvec C))

lemma mixed_sq (P : Op) (C : Mat) (hC : C.IsSymm) (s h : ℝ) :
    (mixed P C s h)^2 ≤ (usq C)^2 *
      upQ s h (xx C) (usq C/6) (mm C) (ell P C) (enn P C) := by
  let Y := Y1 s (usq C / 6) (mm C)
  let Z := upZ s h (xx C) (usq C / 6) (mm C)
  let V := Y • (P *ᵥ bvec C) + Z • bvec C
  have hs : (U C ⬝ᵥ V)^2 ≤ (U C ⬝ᵥ U C)*(V ⬝ᵥ V) := by
    simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (U C) V
  have hV : V ⬝ᵥ V = usq C * (Y^2*enn P C + 2*Y*Z*ell P C + Z^2) := by
    simp only [V,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      dotProduct_comm (P *ᵥ bvec C) (bvec C),ell_eq,enn_eq,
      show bvec C ⬝ᵥ bvec C = usq C from rfl]
    ring
  change (mean C * (U C ⬝ᵥ V))^2 ≤ _
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hs (sq_nonneg (mean C))).trans
  rw [norm_U C hC,hV]
  simp only [upQ,Y,Z,xx]
  exact le_of_eq (by ring)

private lemma shift_trace (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm) (s : ℝ) :
    let P := X - sqr E
    (P*shifted P C s).trace =
      36/5 + var X - 6*c0 s (xx C) (usq C/6) - s*usq C*ell P C := by
  have hj := tr_jordan X (G C) hx (g_symm C hc) (g_trace C hc)
  simp only [shifted,squareOp,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_one,trace_add,trace_sub,trace_smul,smul_eq_mul,tr_k X hx,hj,
    mul_vecMulVec,trace_vecMulVec,dotProduct_comm ((X-sqr E) *ᵥ bvec C) (bvec C),
    ell_eq,var]
  ring

private lemma shift_eval (P : Op) (C : Mat) (hc : C.IsSymm) (s : ℝ) :
    bvec C ⬝ᵥ shifted P C s *ᵥ bvec C =
    usq C * (ell P C-c0 s (xx C) (usq C/6)-s*usq C/2)
      + 3*s/2*mean C*(U C ⬝ᵥ bvec C) := by
  have he : vecMulVec (bvec C) (bvec C) *ᵥ bvec C = usq C • bvec C := by
    rw [vecMulVec_mulVec]
    ext i
    exact mul_comm _ _
  simp only [shifted,squareOp,sub_mulVec,add_mulVec,smul_mulVec,one_mulVec,
    G_on_bvec C hc,he,dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (bvec C) (U C),ell_eq,show bvec C ⬝ᵥ bvec C = usq C from rfl]
  ring

private lemma move_trace (P Y : Op) (h : ℝ) :
    (P*(Y-h•(1:Op))*(Y-h•(1:Op))).trace =
      (P*Y*Y).trace - 2*h*(P*Y).trace + h^2*P.trace := by
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_one,
    trace_sub,trace_smul,smul_eq_mul]
  ring

private lemma move_eval (Y : Op) (b : Vec) (h : ℝ) :
    let q := Y - h • (1:Op)
    ((q *ᵥ b) ⬝ᵥ q *ᵥ b) =
      (Y *ᵥ b ⬝ᵥ Y *ᵥ b) - 2*h*(b ⬝ᵥ Y *ᵥ b) + h^2*(b ⬝ᵥ b) := by
  simp only [sub_mulVec,smul_mulVec,one_mulVec,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,dotProduct_comm (Y *ᵥ b) b]
  ring

lemma identity (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (s h d : ℝ) (hu : 0 < usq C) :
    let P := X - sqr E
    let Y := shifted P C s - h • (1:Op)
    let u := usq C
    let x := xx C
    let m := mm C
    u * objective X C s - u * upH s h d x (u/6) m (ell P C) (enn P C) - mixed P C s h =
      s^3*u*((x-u/6)^3-C.det^2-d) + (2/3)*(u*(P*Y*Y).trace -
        m*((Y *ᵥ bvec C) ⬝ᵥ (Y *ᵥ bvec C))) + 4/3*h*u*(var X-13/4) := by
  have hr := Relax.residual_identity X C hx hc hu s
  dsimp only
  rw [move_trace, move_eval, shift_trace X C hx hc, shift_eval _ C hc, tr_k _ hx]
  simp only [mixed,Relax.mixed,upH,Shift.altitude,Relax.altitude,upZ,dotProduct_add,
    dotProduct_smul,smul_eq_mul,show bvec C ⬝ᵥ bvec C = usq C from rfl] at hr ⊢
  linear_combination hr

lemma zero_identity (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (s h d : ℝ) (hu : usq C = 0) :
    let P := X - sqr E
    let Y := shifted P C s - h • (1:Op)
    objective X C s - upH s h d (xx C) (usq C/6) (mm C) (ell P C) (enn P C) =
      s^3*((xx C-usq C/6)^3-C.det^2-d) + (2/3)*(P*Y*Y).trace +
      4/3*h*(var X-13/4) := by
  have hv := b_zero C hu
  have hU : U C = 0 := dotProduct_self_eq_zero.mp (by rw [norm_U C hc,hu]; norm_num)
  have hg : G C = 0 := by simp [G,hv,hU]
  have he : shifted (X-sqr E) C s = squareOp (X-sqr E) C s := by
    simp [shifted,hv]
  dsimp only
  rw [move_trace, shift_trace X C hx hc,tr_k _ hx, he, complete_square X C hx hc]
  simp only [upH,Shift.altitude,height,H0,X0,mm,ell,enn,hu,div_zero,zero_div,
    mul_zero,zero_mul,hv,hU,hg,mulVec_zero,dotProduct_zero]
  ring

lemma large (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm) (hb : Bounds (X-sqr E) C)
    (s h d : ℝ) (hs : 0 ≤ s) (hv : 0 ≤ h*(var X-13/4))
    (hd : d ≤ (xx C-usq C/6)^3 - C.det^2)
    (hsc : Upper s h d (xx C) (usq C/6) (mm C) (ell (X-sqr E) C) (enn (X-sqr E) C)) :
    0 < objective X C s := by
  let P := X-sqr E
  let Y := shifted P C s - h • (1:Op)
  let H := upH s h d (xx C) (usq C/6) (mm C) (ell P C) (enn P C)
  have hy : Y.IsSymm := (shifted_symm X C hx hc s).sub (isSymm_one.smul _)
  have h1 := mul_nonneg (pow_nonneg hs 3) (sub_nonneg.mpr hd)
  rcases (usq_nn C).eq_or_lt with hu|hu
  · have hr := zero_identity X C hx hc s h d hu.symm
    have ht := hb.trace_nn _ hy
    change 0 ≤ (P*Y*Y).trace at ht
    change objective X C s-H = _ + (2/3)*(P*Y*Y).trace + _ at hr
    have hh : 0 < H := hsc.1
    linarith only [hr,hh,h1,ht,hv]
  have hm : (mixed P C s h)^2 < (usq C * H)^2 := by
    rw [mul_pow]
    exact (mixed_sq P C hc s h).trans_lt
      (mul_lt_mul_of_pos_left hsc.2 (sq_pos_of_pos hu))
  have hh : 0 < usq C * H := mul_pos hu hsc.1
  have hpos : 0 < usq C * H + mixed P C s h := by
    by_contra! hneg
    have hle : usq C * H ≤ -(mixed P C s h) := by linarith only [hneg]
    have ht := pow_le_pow_left₀ hh.le hle 2
    rw [neg_sq] at ht
    exact hm.not_ge ht
  have hr := identity X C hx hc s h d hu
  have hres := hb.trace_le _ hy
  change usq C * objective X C s-usq C * H - mixed P C s h =
    _ + (2/3)*(usq C*(P*Y*Y).trace - mm C*((Y *ᵥ bvec C) ⬝ᵥ (Y *ᵥ bvec C))) + _ at hr
  apply pos_of_mul_pos_right (a := usq C) _ hu.le
  linarith only [hpos,hr,hres,mul_nonneg h1 hu.le,mul_nonneg hv hu.le]

end RA18.Fourth.Spin

