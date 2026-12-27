module
public import RA18.SpinWaveShift
@[expose] public section
/-! The tests imply positivity in each variance regime. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin.Wave
open Relax (shifted shifted_symm Y1 Z1)
open Blend (tilt delta)
open Sharp (adj)
set_option maxHeartbeats 3200000

private def point (P : Op) (C : Mat) (s w a g b e M t : ℝ) :=
  let x := xx C
  let y := usq C/6
  let m := mm C
  altitude s w a g b e M t x y m (ell P C) (enn P C) + (mixed P C s a + correction P C s a (w*(1-g))) / usq C -
    (tilt s x y + w*rho s b x y m)*corr C -
    2*w*b*s^2*mean C*(U C ⬝ᵥ P *ᵥ bvec C)

private lemma point_bound (P : Op) (C : Mat) (hC : C.IsSymm)
    (s w a g b e M t : ℝ) (hu : 0 < usq C) :
    let x := xx C
    let y := usq C/6
    let m := mm C
    (point P C s w a g b e M t - altitude s w a g b e M t x y m (ell P C) (enn P C))^2 ≤
      radiusSq s w a g b x y m (ell P C) (enn P C) := by
  let Y := coeffY s w g b (usq C / 6) (mm C)
  let Z := coeffZ s w a g b (xx C) (usq C/6) (mm C)
  let V := Y • (P *ᵥ bvec C) + Z • bvec C
  have hs : (U C ⬝ᵥ V)^2 ≤ (U C ⬝ᵥ U C)*(V ⬝ᵥ V) := by
    simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (U C) V
  have hV : V ⬝ᵥ V = usq C * (Y^2*enn P C + 2*Y*Z*ell P C + Z^2) := by
    simp only [V,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      dotProduct_comm (P *ᵥ bvec C) (bvec C),ell_eq,enn_eq,
      show bvec C ⬝ᵥ bvec C = usq C from rfl]
    ring
  have e₀ : usq C * (point P C s w a g b e M t -
      altitude s w a g b e M t (xx C) (usq C/6) (mm C) (ell P C) (enn P C)) =
      mean C * (U C ⬝ᵥ V) := by
    simp only [point, V,Y,Z,mixed,correction,rho,coeffY,coeffZ,dotProduct_add,dotProduct_smul,smul_eq_mul]
    field_simp
    linear_combination -(tilt s (xx C) (usq C/6) + w*(Blend.loss s (xx C) (usq C/6) (mm C)-2*b*s^2*(mm C)*(6*(usq C/6)))) *
      (corr_eq C)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu)
  rw [← mul_pow,e₀,mul_pow]
  apply (mul_le_mul_of_nonneg_left hs (sq_nonneg (mean C))).trans
  rw [norm_U C hC,hV]
  simp only [radiusSq,Y,Z,xx]
  exact le_of_eq (by ring)

private lemma point_pos (P : Op) (C : Mat) (hc : C.IsSymm) (s w a g b e M t : ℝ)
    (ht : Test s w a g b e M t (xx C) (usq C/6) (mm C) (ell P C) (enn P C)) :
    0 < point P C s w a g b e M t := by
  rcases (usq_nn C).eq_or_lt with hu|hu
  · have hv := b_zero C hu.symm
    simpa only [point,corr,← hu,hv,div_zero,mul_zero,sub_zero,add_zero,
      mulVec_zero,dotProduct_zero] using ht.1
  have hs := (point_bound P C hc s w a g b e M t hu).trans_lt ht.2
  by_contra! hh
  linarith only [hs,mul_nonpos_of_nonpos_of_nonneg hh ht.1.le,
    sq_nonneg (point P C s w a g b e M t)]


private lemma combine (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (hb : Bounds (X-sqr E) C) (s w a g b e M : ℝ) (hs : 0 ≤ s)
    (hw : 0 ≤ w) (he : 0 < e) (hm : var X ≤ M) :
    point (X-sqr E) C s w a g b e M (var X) ≤ (1+w) * objective X C s := by
  have hh := mul_le_mul_of_nonneg_left (harmonic X C s g b M e hs hx hc hb hm he) hw
  have hl := shift_lower X C hx hc hb s a (w*(1-g)) hs
  simp only [point,altitude]
  linarith only [hh,hl]

theorem range_pos (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (hb : Bounds (X-sqr E) C) (t M : ℝ) (ht : t ≤ var X) (hm : var X ≤ M)
    (htest : test t M (xx C) (usq C/6) (mm C)
      (ell (X-sqr E) C) (enn (X-sqr E) C)) :
    0 < objective X C (183/200) := by
  have hs : 0 ≤ (183:ℝ)/200 := by norm_num
  obtain ⟨w,a,g,b,e,hw,he,h0,h1⟩ := htest
  have h0 := point_pos _ _ hc _ _ _ _ _ _ _ _ h0
  have h1 := point_pos _ _ hc _ _ _ _ _ _ _ _ h1
  have hp : 0 < point (X-sqr E) C (183/200) w a g b e M (var X) := by
    let T := point (X-sqr E) C (183/200) w a g b e M
    have hv (r : ℝ) : T r = T 0 + r*(T 1-T 0) := by
      unfold T point altitude adj lower
      ring
    change 0 < T (var X)
    change 0 < T t at h0
    change 0 < T M at h1
    rw [hv] at h0 h1 ⊢
    rcases le_total (T 1-T 0) 0 with hd|hd
    · linarith only [h1,mul_le_mul_of_nonpos_right hm hd]
    linarith only [h0,mul_le_mul_of_nonneg_right ht hd]
  exact pos_of_mul_pos_right (hp.trans_le (combine X C hx hc hb _ _ _ _ _ _ M hs hw he hm))
    (by positivity)

theorem high_pos (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (hb : Bounds (X-sqr E) C) (hm : 7/2 ≤ var X)
    (htest : high (xx C) (usq C/6) (mm C)
      (ell (X-sqr E) C) (enn (X-sqr E) C)) :
    0 < objective X C (183/200) := by
  obtain ⟨a,ha,h⟩ := htest
  have hp := point_pos _ _ hc _ _ _ _ _ _ _ _ h
  have hl := shift_lower X C hx hc hb (183/200) a 0 (by norm_num)
  simp only [point,altitude,adj,zero_mul,mul_zero] at hp hl
  linarith only [hp,hl,mul_nonneg ha (sub_nonneg.mpr hm)]

end RA18.Fourth.Spin.Wave
