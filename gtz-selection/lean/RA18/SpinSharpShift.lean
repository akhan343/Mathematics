module
public import RA18.SpinSharpMoment
public import RA18.SpinLarge
@[expose] public section
/-! The tests imply positivity in each variance regime. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin.Sharp
open Relax (shifted shifted_symm Y1 Z1)
open Blend (tilt delta)
set_option maxHeartbeats 3200000

private def point (P : Op) (C : Mat) (s k w b h M t : ℝ) :=
  let x := xx C
  let y := usq C/6
  let m := mm C
  altitude s k w b h M t x y m (ell P C) (enn P C) + mixed P C s h / usq C -
    (tilt s x y + w*linear s k b t x y m)*corr C -
    2*w*b*s^2*mean C*(U C ⬝ᵥ P *ᵥ bvec C)

private lemma point_bound (P : Op) (C : Mat) (hC : C.IsSymm)
    (s k w b h M t : ℝ) (hu : 0 < usq C) :
    let x := xx C
    let y := usq C/6
    let m := mm C
    (point P C s k w b h M t - altitude s k w b h M t x y m (ell P C) (enn P C))^2 ≤
      radiusSq s k w b h t x y m (ell P C) (enn P C) := by
  let Y := coeffY s w b (usq C / 6) (mm C)
  let Z := coeffZ s k w b h t (xx C) (usq C/6) (mm C)
  let V := Y • (P *ᵥ bvec C) + Z • bvec C
  have hs : (U C ⬝ᵥ V)^2 ≤ (U C ⬝ᵥ U C)*(V ⬝ᵥ V) := by
    simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (U C) V
  have hV : V ⬝ᵥ V = usq C * (Y^2*enn P C + 2*Y*Z*ell P C + Z^2) := by
    simp only [V,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      dotProduct_comm (P *ᵥ bvec C) (bvec C),ell_eq,enn_eq,
      show bvec C ⬝ᵥ bvec C = usq C from rfl]
    ring
  have e : usq C * (point P C s k w b h M t -
      altitude s k w b h M t (xx C) (usq C/6) (mm C) (ell P C) (enn P C)) =
      mean C * (U C ⬝ᵥ V) := by
    simp only [point, V,Y,Z,mixed,coeffY,coeffZ,dotProduct_add,dotProduct_smul,smul_eq_mul]
    field_simp
    linear_combination -(tilt s (xx C) (usq C/6) + w*linear s k b t (xx C) (usq C/6) (mm C)) *
      (corr_eq C)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu)
  rw [← mul_pow,e,mul_pow]
  apply (mul_le_mul_of_nonneg_left hs (sq_nonneg (mean C))).trans
  rw [norm_U C hC,hV]
  simp only [radiusSq,Y,Z,xx]
  exact le_of_eq (by ring)

private lemma point_pos (P : Op) (C : Mat) (hc : C.IsSymm) (s k w b h M t : ℝ)
    (ht : Test s k w b h M t (xx C) (usq C/6) (mm C) (ell P C) (enn P C)) :
    0 < point P C s k w b h M t := by
  rcases (usq_nn C).eq_or_lt with hu|hu
  · have hv := b_zero C hu.symm
    simpa only [point,corr,← hu,hv,div_zero,mul_zero,sub_zero,add_zero,
      mulVec_zero,dotProduct_zero] using ht.1
  have hs := (point_bound P C hc s k w b h M t hu).trans_lt ht.2
  by_contra! hh
  linarith only [hs,mul_nonpos_of_nonpos_of_nonneg hh ht.1.le,
    sq_nonneg (point P C s k w b h M t)]

private lemma shift_lower (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (hb : Bounds (X-sqr E) C) (s h : ℝ) (hs : 0 ≤ s) :
    let P := X-sqr E
    let x := xx C
    let y := usq C/6
    adj s h (var X) x y (mm C) (ell P C) (enn P C) + mixed P C s h / usq C -
      tilt s x y*corr C ≤ objective X C s := by
  let P := X-sqr E
  let Y := shifted P C s - h • (1:Op)
  have hy : Y.IsSymm := (shifted_symm X C hx hc s).sub (isSymm_one.smul _)
  have hd := mul_le_mul_of_nonneg_left (Blend.det_improved C hc) (pow_nonneg hs 3)
  dsimp only [adj,tilt]
  rcases (usq_nn C).eq_or_lt with hu|hu
  · have hr := zero_identity X C hx hc s h (delta (xx C) (usq C/6)) hu.symm
    have ht := hb.trace_nn _ hy
    dsimp only [P,Y] at hr ht
    rw [show mixed _ _ _ _ / usq C = 0 from by rw [← hu,div_zero]]
    linarith only [hr,ht,hd]
  have hr := identity X C hx hc s h (delta (xx C) (usq C/6)) hu
  have ht := hb.trace_le _ hy
  dsimp only [P,Y] at hr ht
  apply le_of_mul_le_mul_left _ hu
  rw [mul_sub,mul_add,mul_div_cancel₀ _ hu.ne']
  linarith only [hr,ht,mul_le_mul_of_nonneg_left hd hu.le]

private lemma zero_test (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (hb : Bounds (X-sqr E) C) (s h t : ℝ) (hs : 0 ≤ s)
    (hm : 0 ≤ h*(var X-t))
    (ht : Test s 0 0 0 h 0 t (xx C) (usq C/6) (mm C)
      (ell (X-sqr E) C) (enn (X-sqr E) C)) :
    0 < objective X C s := by
  have hp := point_pos _ C hc _ _ _ _ _ _ _ ht
  have hl := shift_lower X C hx hc hb s h hs
  simp only [point,altitude,adj,zero_mul,mul_zero] at hp hl
  linarith only [hp,hl,hm]

private lemma combine (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (hb : Bounds (X-sqr E) C) (s k w b h M : ℝ) (hs : 0 ≤ s)
    (hw : 0 ≤ w) (hm : var X ≤ M) :
    point (X-sqr E) C s k w b h M (var X) ≤ (1+w) * objective X C s := by
  have hh := mul_le_mul_of_nonneg_left (harmonic X C s k b M hs hx hc hb hm) hw
  have hl := shift_lower X C hx hc hb s h hs
  simp only [point,altitude]
  linarith only [hh,hl]

theorem range_pos (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (hb : Bounds (X-sqr E) C) (t M : ℝ) (ht : t ≤ var X) (hm : var X ≤ M)
    (htest : rangeTest t M (xx C) (usq C/6) (mm C)
      (ell (X-sqr E) C) (enn (X-sqr E) C)) :
    0 < objective X C (61/67) := by
  have hs : 0 ≤ (61:ℝ)/67 := by norm_num
  rcases htest with h|⟨k,w,b,h,hw,h0,h1⟩
  · exact zero_test X C hx hc hb (61/67) 0 0 hs (by simp) h
  have h0 := point_pos _ _ hc _ _ _ _ _ _ _ h0
  have h1 := point_pos _ _ hc _ _ _ _ _ _ _ h1
  have hp : 0 < point (X-sqr E) C (61/67) k w b h M (var X) := by
    let T := point (X-sqr E) C (61/67) k w b h M
    have he (r : ℝ) : T r = T 0 + r*(T 1-T 0) := by
      unfold T point altitude adj lower linear
      ring
    change 0 < T (var X)
    change 0 < T t at h0
    change 0 < T M at h1
    rw [he] at h0 h1 ⊢
    rcases le_total (T 1-T 0) 0 with hd|hd
    · linarith only [h1,mul_le_mul_of_nonpos_right hm hd]
    linarith only [h0,mul_le_mul_of_nonneg_right ht hd]
  exact pos_of_mul_pos_right (hp.trans_le (combine X C hx hc hb _ _ _ _ _ M hs hw hm))
    (by positivity)

theorem high_pos (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (hb : Bounds (X-sqr E) C) (hm : cutoff (usq C/6) ≤ var X)
    (htest : highTest (xx C) (usq C/6) (mm C)
      (ell (X-sqr E) C) (enn (X-sqr E) C)) :
    0 < objective X C (61/67) := by
  rcases htest with h|h
  · exact zero_test X C hx hc hb (61/67) 0 0 (by norm_num) (by simp) h
  exact zero_test X C hx hc hb (61/67) (11/50) _ (by norm_num)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hm)) h

end RA18.Fourth.Spin.Sharp
