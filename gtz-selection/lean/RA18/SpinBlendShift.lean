module
public import RA18.SpinBlendMoment
public import RA18.SpinLarge
@[expose] public section
/-! Combining the two lower bounds before Cauchy--Schwarz. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin.Blend
open Relax (shifted shifted_symm Y1 Z1)
set_option maxHeartbeats 2400000

private def mixedVec (P : Op) (C : Mat) (s w : ℝ) :=
  let x := xx C
  let y := usq C/6
  let m := mm C
  let Z := Z1 s x y m - tilt s x y - w*loss s x y m
  mean C * (U C ⬝ᵥ (Y1 s y m • (P *ᵥ bvec C) + Z • bvec C))

private lemma mixed_eq (P : Op) (C : Mat) (s w : ℝ) :
    let x := xx C
    let y := usq C/6
    mixedVec P C s w = mixed P C s 0 -
      (tilt s x y + w*loss s x y (mm C)) * (usq C * corr C) := by
  simp only [corr_eq,mixedVec,mixed,upZ,dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring

private lemma mixed_bound (P : Op) (C : Mat) (hC : C.IsSymm) (s w : ℝ) :
    (mixedVec P C s w)^2 ≤ (usq C)^2 *
      mixQ s w (xx C) (usq C/6) (mm C) (ell P C) (enn P C) := by
  let Y := Y1 s (usq C / 6) (mm C)
  let Z := Z1 s (xx C) (usq C/6) (mm C) - tilt s (xx C) (usq C/6) -
    w*loss s (xx C) (usq C/6) (mm C)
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
  simp only [mixQ,Y,Z,xx]
  exact le_of_eq (by ring)

private lemma add_pos (a m : ℝ) (ha : 0 < a) (hk : m^2 < a^2) : 0 < a + m := by
  by_contra! hn
  have hp : a ≤ -m := by linarith only [hn]
  have ht := pow_le_pow_left₀ ha.le hp 2
  rw [neg_sq] at ht
  exact hk.not_ge ht

private lemma high (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (hb : Bounds (X-sqr E) C)
    (s h : ℝ) (hs : 0 ≤ s) (hv : 0 ≤ h*(var X-endV (usq C/6)))
    (hsc : High s h (xx C) (usq C/6) (mm C) (ell (X-sqr E) C) (enn (X-sqr E) C)) :
    0 < objective X C s := by
  let P := X-sqr E
  let Y := shifted P C s - h • (1:Op)
  let H := heightB s h (xx C) (usq C/6) (mm C) (ell P C) (enn P C)
  have hy : Y.IsSymm := (shifted_symm X C hx hc s).sub (isSymm_one.smul _)
  have h1 := mul_nonneg (pow_nonneg hs 3) (sub_nonneg.mpr hb.det_le)
  rcases (usq_nn C).eq_or_lt with hu|hu
  · have hr := zero_identity X C hx hc s h 0 hu.symm
    have ht := hb.trace_nn _ hy
    change 0 ≤ (P*Y*Y).trace at ht
    have hh : 0 < H := hsc.1
    dsimp only [H,heightB,P,Y] at hh hr ht
    linarith only [hr,hh,h1,ht,hv]
  have hm : (mixed P C s h)^2 < (usq C * H)^2 := by
    rw [mul_pow]
    exact (mixed_sq P C hc s h).trans_lt
      (mul_lt_mul_of_pos_left hsc.2 (sq_pos_of_pos hu))
  have hpos := add_pos _ _ (mul_pos hu hsc.1) hm
  have hr := identity X C hx hc s h 0 hu
  have hres := hb.trace_le _ hy
  dsimp only [P,Y,H,heightB] at hpos hr hres
  apply pos_of_mul_pos_right (a := usq C) _ hu.le
  linarith only [hpos,hr,hres,mul_nonneg h1 hu.le,mul_nonneg hv hu.le]

private lemma shifted_lower (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (hb : Bounds (X-sqr E) C) (hu : 0 < usq C) (s : ℝ) (hs : 0 ≤ s) :
    let P := X-sqr E
    let x := xx C
    let y := usq C/6
    let m := mm C
    usq C * (heightB s 0 x y m (ell P C) (enn P C) + s^3*delta x y - tilt s x y*corr C) +
      mixed P C s 0 ≤ usq C * objective X C s := by
  have hr := identity X C hx hc s 0 0 hu
  have hres := hb.trace_le _ (shifted_symm X C hx hc s)
  have hd := mul_le_mul_of_nonneg_left (det_improved C hc)
    (mul_nonneg (pow_nonneg hs 3) hu.le)
  simp only [zero_smul,sub_zero,heightB,tilt] at hr ⊢
  linarith only [hr,hres,hd]

private lemma bound_intercept (P : Op) (C : Mat) (hc : C.IsSymm) (hu : 0 < usq C)
    (s w b v t : ℝ)
    (h : Mixed s w b v t (xx C) (usq C/6) (mm C) (ell P C) (enn P C)) :
    0 < usq C * mixH s w b v t (xx C) (usq C/6) (mm C) (ell P C) (enn P C) +
      mixedVec P C s w := by
  apply add_pos _ _ (mul_pos hu h.1)
  rw [mul_pow]
  exact (mixed_bound _ _ hc _ _).trans_lt (mul_lt_mul_of_pos_left h.2 (sq_pos_of_pos hu))

private lemma line_pos (a d t M : ℝ) (h : 0 ≤ t) (ht : t ≤ M)
    (h0 : 0 < a) (h1 : 0 < a + M*d) : 0 < a+t*d := by
  rcases le_total d 0 with hd|hd
  · linarith only [h1,mul_le_mul_of_nonpos_right ht hd]
  exact _root_.add_pos_of_pos_of_nonneg h0 (mul_nonneg h hd)

private lemma blend (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (hb : Bounds (X-sqr E) C) (hu : 0 < usq C) (s w b v : ℝ) (hs : 0 ≤ s)
    (hw : 0 ≤ w) (hb' : 0 ≤ b) (hv : 0 < v) (hm : var X ≤ endV (usq C/6))
    (h₀ : Mixed s w b v 0 (xx C) (usq C/6) (mm C) (ell (X-sqr E) C) (enn (X-sqr E) C))
    (h₁ : Mixed s w b v (endV (usq C/6)) (xx C) (usq C/6) (mm C)
      (ell (X-sqr E) C) (enn (X-sqr E) C)) :
    0 < objective X C s := by
  let P := X-sqr E
  let M := endV (usq C/6)
  let H (t : ℝ) := usq C * mixH s w b v t (xx C) (usq C/6)
    (mm C) (ell P C) (enn P C) + mixedVec P C s w
  have h0 : 0 < H 0 := bound_intercept _ _ hc hu _ _ _ _ _ h₀
  have h1 : 0 < H M := bound_intercept _ _ hc hu _ _ _ _ _ h₁
  have hp : 0 < H (var X) := by
    let d := usq C*w*(lowerSlope s v (xx C) (usq C/6) (ell P C)-b)
    have he (t : ℝ) : H t = H 0 + t*d := by unfold H d mixH; ring
    rw [he M] at h1
    rw [he]
    exact line_pos _ _ _ M (var_nonneg _ hx) hm h0 h1
  have low := harmonic X C s v hs hv hx hc hb hm
  have hs₁ := shifted_lower X C hx hc hb hu s hs
  have h₂ := mul_le_mul_of_nonneg_left low (mul_nonneg hu.le hw)
  have h₃ := mul_le_mul_of_nonneg_left (var_lower X C hx hc hu)
    (mul_nonneg (mul_nonneg hu.le hw) hb')
  dsimp only [H,mixH,P] at hp
  rw [mixed_eq] at hp
  dsimp only at hs₁ h₂
  apply pos_of_mul_pos_right (a := usq C*(1+w)) _ (by positivity)
  linarith only [hp,hs₁,h₂,h₃]

private lemma zerotest (x L N m : ℝ) (hx' : x ≤ 1) :
    Lower (10/11) (7/2) 0 0 x 0 m L N := by
  have ha : 0 < loA (10/11) (7/2) 0 x 0 m L N := by
    unfold loA gain c0
    linarith only [hx',mul_le_mul_of_nonneg_right hx' (sq_nonneg x),sq_nonneg (1-x)]
  have hs : 2/5 ≤ slope (10/11) (7/2) x 0 := by
    unfold slope c0
    linarith only [hx']
  have hh : 1 < loH (10/11) (7/2) 0 x 0 m L N := by
    unfold loH
    linarith only [ha,hs]
  have hq : loQ (10/11) (7/2) 0 x 0 L < 1 := by
    norm_num [loQ,remQ]
  exact ⟨ha,zero_lt_one.trans hh,hq.trans_le (one_le_pow₀ hh.le)⟩

theorem by_cases_of_tests (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (hb : Bounds (X-sqr E) C)
    (tests : Tests (xx C) (usq C/6) (mm C) (ell (X-sqr E) C) (enn (X-sqr E) C)) :
    0 < objective X C (10/11) := by
  obtain ⟨ha,hb'⟩ := tests
  have hs : 0 ≤ (10:ℝ)/11 := by norm_num
  have hz : 0 ≤ 0 * (var X-endV (usq C/6)) := by simp
  rcases le_total (var X) (endV (usq C/6)) with hv|hv
  · rcases (usq_nn C).eq_or_lt with hu|hu
    · have hV : var X ≤ 13/4 := by simpa [endV,← hu] using hv
      have hr : corr C = 0 := by simp [corr,← hu]
      apply small X C hx hc hb (10/11) (7/2) 0 0 hs hV (by rw [hr]) hr.le
      rw [← hu,zero_div]
      exact zerotest _ _ _ _ hb.xhi
    rcases hb' with h|⟨w,b,v,hw,hb₀,hv₀,h₀,h₁⟩
    · exact high X C hx hc hb _ _ hs hz h
    exact blend X C hx hc hb hu _ w b v hs hw hb₀ hv₀ hv h₀ h₁
  rcases ha with h|h
  · exact high X C hx hc hb _ _ hs hz h
  exact high X C hx hc hb _ _ hs
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hv)) h

end RA18.Fourth.Spin.Blend

