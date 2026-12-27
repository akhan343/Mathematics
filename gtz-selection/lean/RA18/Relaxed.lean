module
public import RA18.FourthSupport
public import RA18.RelaxedBernstein
@[expose] public section
/-! A relaxed cubic inequality used only after taking one derivative
of the reciprocal polynomial in rank four. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Relax

def shifted (P : Op) (C : Mat) (s : ℝ) :=
  squareOp P C s - s • vecMulVec (bvec C) (bvec C)

lemma shifted_symm (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm) (s : ℝ) :
    (shifted (X - sqr E) C s).IsSymm := by
  have hb : (vecMulVec (bvec C) (bvec C)).IsSymm := transpose_vecMulVec _ _
  exact (square_symm X C h hC s).sub (hb.smul s)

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

theorem between_zero_and (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ x = y*p := by
  rcases (hx.trans hy).eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  exact ⟨x/y,div_nonneg hx h.le,(div_le_iff₀ h).mpr (by linarith),
    (mul_div_cancel₀ x h.ne').symm⟩

theorem scalar_pos (P : Op) (C : Mat) (h : Bounds P C) :
    let x := xx C
    let y := usq C / 6
    let m := mm C
    let L := ell P C
    let N := enn P C
    0 < altitude (11/12) x y m L N ∧
    rad (11/12) x y m L N < (altitude (11/12) x y m L N)^2 := by
  have hl := h.mlo.trans h.mle
  obtain ⟨l,hl₀,hl₁,hl'⟩ := between_zero_and _ _ hl h.lhi
  obtain ⟨p,hp₀,hp₁,hp'⟩ := between_zero_and _ _ h.mlo h.mle
  obtain ⟨n,hn₀,hn₁,hn'⟩ := between_zero_and (enn P C - (ell P C)^2)
    (ell P C * (3-ell P C)) (sub_nonneg.mpr h.nlo) (by linarith only [h.nhi])
  have he : (ell P C)^2 + ell P C * (3-ell P C) * n = enn P C := by linarith only [hn']
  have hv := cube_pos (xx C) p l n h.xlo h.xhi hp₀ hp₁ hl₀ hl₁ hn₀ hn₁
  simp only [objH,objD,← hl',← hp',h.ident,he,sub_pos] at hv
  exact hv

def mixed (P : Op) (C : Mat) (s : ℝ) :=
  let Y := Y1 s (usq C / 6) (mm C)
  let Z := Z1 s (xx C) (usq C / 6) (mm C)
  mean C * (U C ⬝ᵥ (Y • (P *ᵥ bvec C) + Z • bvec C))

private lemma ell_eq (P : Op) (C : Mat) (hu : 0 < usq C) :
    (bvec C ⬝ᵥ P *ᵥ bvec C) = usq C * ell P C := by
  rw [ell,mul_div_cancel₀ _ hu.ne']

private lemma enn_eq (P : Op) (C : Mat) (hu : 0 < usq C) :
    ((P *ᵥ bvec C) ⬝ᵥ P *ᵥ bvec C) = usq C * enn P C := by
  rw [enn,mul_div_cancel₀ _ hu.ne']

lemma mixed_sq (P : Op) (C : Mat) (hC : C.IsSymm) (hu : 0 < usq C) (s : ℝ) :
    (mixed P C s)^2 ≤ (usq C)^2 *
      rad s (xx C) (usq C/6) (mm C) (ell P C) (enn P C) := by
  let Y := Y1 s (usq C / 6) (mm C)
  let Z := Z1 s (xx C) (usq C / 6) (mm C)
  let V := Y • (P *ᵥ bvec C) + Z • bvec C
  have hs : (U C ⬝ᵥ V)^2 ≤ (U C ⬝ᵥ U C)*(V ⬝ᵥ V) := by
    simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (U C) V
  have hV : V ⬝ᵥ V = usq C * (Y^2*enn P C + 2*Y*Z*ell P C + Z^2) := by
    simp only [V,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      dotProduct_comm (P *ᵥ bvec C) (bvec C),ell_eq P C hu,enn_eq P C hu,
      show bvec C ⬝ᵥ bvec C = usq C from rfl]
    ring
  change (mean C * (U C ⬝ᵥ V))^2 ≤ _
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hs (sq_nonneg (mean C))).trans
  rw [norm_U C hC,hV]
  simp only [rad,Y,Z,xx]
  exact le_of_eq (by ring)

lemma residual_identity (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hu : 0 < usq C) (s : ℝ) :
    let P := X - sqr E
    let Y := shifted P C s
    let u := usq C
    let x := xx C
    let m := mm C
    u * (objective X C s + (3/4)*s^3*C.det^2) - u * altitude s x (u/6) m (ell P C) (enn P C) - mixed P C s =
      (1/4)*s^3*u*((x-u/6)^3-C.det^2) + (2/3)*(u*(P*Y*Y).trace -
        m*((Y *ᵥ bvec C) ⬝ᵥ (Y *ᵥ bvec C))) := by
  let P := X - sqr E
  have ha : squareOp P C s *ᵥ bvec C = P *ᵥ bvec C +
      (3*s/2) • (mean C • U C + (usq C/3) • bvec C) -
      c0 s (xx C) (usq C / 6) • bvec C := by
    rw [squareOp,sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,G_on_bvec C hC]
  have h₁ := ell_eq P C hu
  have h₂ := enn_eq P C hu
  have hc := dotProduct_comm (P *ᵥ bvec C) (bvec C)
  have hc' := dotProduct_comm (P *ᵥ bvec C) (U C)
  simp only [P] at ha h₁ h₂ hc hc'
  have ht := shifted_trace _ _ (P_symm X h) (square_symm X C h hC s) (bvec C) s
  have hz (Y : Op) : (Y - s • vecMulVec (bvec C) (bvec C)) *ᵥ bvec C =
      Y *ᵥ bvec C - s • ((bvec C ⬝ᵥ bvec C) • bvec C) := by
    rw [sub_mulVec,smul_mulVec,vv_mul]
  simp only [complete_square X C h hC,shifted,ht,ha,hz,G,mixed,add_dotProduct,dotProduct_add,
    sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    hc,hc',dotProduct_comm (bvec C) (U C),h₁,h₂,norm_U C hC,
    show bvec C ⬝ᵥ bvec C = usq C from rfl]
  simp only [altitude,Y1,Z1,height,H0,X0,Y0,Z0,c0,xx]
  ring


private lemma positive_nonzero (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hb : Bounds (X - sqr E) C) (hu : 0 < usq C) : 0 < objective X C (11/12) + (3/4)*(11/12)^3*C.det^2 := by
  let P := X - sqr E
  let s : ℝ := 11/12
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
  have hres : 0 ≤ usq C * (objective X C s + (3/4)*s^3*C.det^2) - usq C * H - mixed P C s := by
    rw [show usq C * (objective X C s + (3/4)*s^3*C.det^2) - usq C * H - mixed P C s = _ from
      residual_identity X C h hC hu s]
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hs _)) hu.le)
      (sub_nonneg.mpr hb.det_le)) (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (hb.trace_le _ (shifted_symm X C h hC s))))
  have hf : 0 < usq C * (objective X C s + (3/4)*s^3*C.det^2) := by linarith only [hpos,hres]
  exact pos_of_mul_pos_right hf hu.le

private lemma positive_zero (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hb : Bounds (X - sqr E) C) (hu : usq C = 0) : 0 < objective X C (11/12) + (3/4)*(11/12)^3*C.det^2 := by
  have hv : bvec C = 0 := dotProduct_self_eq_zero.mp hu
  have hU : U C = 0 := dotProduct_self_eq_zero.mp (by rw [norm_U C hC,hu]; norm_num)
  have hg : G C = 0 := by simp [G,hv,hU]
  have h₁ := (scalar_pos _ _ hb).1
  have h₂ := hb.trace_nn _ (square_symm X C h hC (11/12))
  have h₃ := hb.det_le
  simp only [altitude,height,H0,X0,mm,ell,enn,hu,div_zero,zero_div,mul_zero,zero_mul,add_zero,sub_zero] at h₁
  rw [complete_square X C h hC (11/12)]
  simp only [hu,hv,hU,hg,mulVec_zero,dotProduct_zero,zero_div,mul_zero,
    add_zero,sub_zero] at h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem positive_form (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hb : Bounds (X - sqr E) C) : 0 < objective X C (11/12) + (3/4)*(11/12)^3*C.det^2 := by
  have hnn : 0 ≤ usq C := by
    rw [← hb.ident]
    exact mul_nonneg hb.mlo (sub_nonneg.mpr hb.xhi)
  rcases hnn.eq_or_lt with hu|hu
  · exact positive_zero X C h hC hb hu.symm
  · exact positive_nonzero X C h hC hb hu

theorem positive {ι : Type} [Fintype ι] (A : Frame ι 3) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (hs : ∑ i, d i = 1) (hb : Balanced A d)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 11/12) :
    0 < objective (T A d) (R A d) s + (3/4)*s^3*(R A d).det^2 := by
  let t := Real.sqrt (s / (11/12))
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht : t^2 = s / (11/12) := Real.sq_sqrt (by positivity)
  have ht1 : t ≤ 1 := by nlinarith only [ht,hs1]
  have h := positive_form (T A d) (t • R A d) (T_normal A d hb)
    (R_symm A d t) (scaled_bounds A d hd hs hb t ht0 ht1)
  rw [objective_scale,ht,show (11/12:ℝ) * (s / (11/12)) = s by ring] at h
  rw [det_smul,Fintype.card_fin] at h
  simp only [J] at h
  have he : t^6 = (s / (11/12))^3 := by rw [← ht,← pow_mul]
  rw [show (3/4:ℝ)*(11/12)^3*(t^3*(R A d).det)^2 = (3/4)*s^3*(R A d).det^2 by
    rw [mul_pow,← pow_mul,show (3:ℕ)*2 = 6 from rfl,he]; ring] at h
  exact h


end RA18.Fourth.Relax

namespace RA18.Volume
open RA18.Fourth
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The cubic with three quarters of the leading term removed.
The mass allowance uses only the rows on the specified support. -/
theorem relaxed_base (law : Laws ι 3) (A : Frame ι 3) (d : ι → ℝ)
    (ha : isotropic A d) (hd : ∀ i, 0 < d i) (L : Finset ι)
    (hL : ∀ i, i ∉ L → A i = 0) (x : ℝ) (hx : 0 ≤ x)
    (hu : x * (∑ i ∈ L, d i) ≤ 11/12) : 0 < poly A d x + (3/4)*x^3 := by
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
  have h := Relax.positive (W*B) p hp ht hb (x*s) (mul_nonneg hx hs.le) hu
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
  have h' := mul_pos (pow_pos hs 3) h
  have hR₀ : R A d = 1 := by rw [Fourth.R_sum]; exact ha
  have he : s^3 * (R (W * B) p).det = B.det^2 := by
    have he := congrArg Matrix.det hR.symm
    rw [det_smul,Fintype.card_fin,R_mul A d B,hR₀,Matrix.mul_one,det_mul,det_transpose] at he
    rw [sq]
    exact he
  rw [mul_add,← objective_mass,← hT,← hR,profile_position A d ha,profile_real law A d ha,
    Complex.ofReal_re] at h'
  apply pos_of_mul_pos_right (a := B.det^4) _ (by positivity)
  convert h' using 1
  linear_combination -(3/4)*x^3*(s^3*(R (W*B) p).det+B.det^2)*he

#print axioms relaxed_base

end RA18.Volume
