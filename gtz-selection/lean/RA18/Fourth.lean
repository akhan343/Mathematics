module
public import RA18.MomentSquare
public import RA18.MomentScale
public import RA18.MomentBounds
public import RA18.FourthBernstein
@[expose] public section
/-! Positivity of the fourth-moment polynomial throughout [0,7/8]. -/

noncomputable section
open Matrix Finset
namespace RA18.Fourth

private theorem between_zero_and (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) :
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
    0 < height (7/8) x y m L N ∧
    radicand (7/8) x y m L N < (height (7/8) x y m L N)^2 := by
  have hl := h.mlo.trans h.mle
  obtain ⟨l,hl₀,hl₁,hl'⟩ := between_zero_and _ _ hl h.lhi
  obtain ⟨p,hp₀,hp₁,hp'⟩ := between_zero_and _ _ h.mlo h.mle
  obtain ⟨n,hn₀,hn₁,hn'⟩ := between_zero_and (enn P C - (ell P C)^2)
    (ell P C * (3-ell P C)) (sub_nonneg.mpr h.nlo) (by linarith only [h.nhi])
  have he : (ell P C)^2 + ell P C * (3-ell P C) * n = enn P C := by linarith only [hn']
  have hv := cube_pos (xx C) p l n h.xlo h.xhi hp₀ hp₁ hl₀ hl₁ hn₀ hn₁
  simp only [objH,objD,← hl',← hp',h.ident,he,sub_pos] at hv
  exact hv

private def mixed (P : Op) (C : Mat) (s : ℝ) :=
  let Y := Y0 s (usq C / 6) (mm C)
  let Z := Z0 s (xx C) (usq C / 6) (mm C)
  mean C * (U C ⬝ᵥ (Y • (P *ᵥ bvec C) + Z • bvec C))

private lemma ell_eq (P : Op) (C : Mat) (hu : 0 < usq C) :
    (bvec C ⬝ᵥ P *ᵥ bvec C) = usq C * ell P C := by
  rw [ell,mul_div_cancel₀ _ hu.ne']

private lemma enn_eq (P : Op) (C : Mat) (hu : 0 < usq C) :
    ((P *ᵥ bvec C) ⬝ᵥ P *ᵥ bvec C) = usq C * enn P C := by
  rw [enn,mul_div_cancel₀ _ hu.ne']

private lemma mixed_sq (P : Op) (C : Mat) (hC : C.IsSymm) (hu : 0 < usq C) (s : ℝ) :
    (mixed P C s)^2 ≤ (usq C)^2 *
      radicand s (xx C) (usq C/6) (mm C) (ell P C) (enn P C) := by
  let Y := Y0 s (usq C / 6) (mm C)
  let Z := Z0 s (xx C) (usq C / 6) (mm C)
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
  simp only [radicand,Y,Z,xx]
  exact le_of_eq (by ring)

private lemma residual_identity (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hu : 0 < usq C) (s : ℝ) :
    let P := X - sqr E
    let Y := squareOp P C s
    let u := usq C
    let x := xx C
    let m := mm C
    u * objective X C s - u * height s x (u/6) m (ell P C) (enn P C) - mixed P C s =
      s^3*u*((x-u/6)^3-C.det^2) + (2/3)*(u*(P*Y*Y).trace -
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
  simp only [complete_square X C h hC,ha,G,mixed,add_dotProduct,dotProduct_add,
    sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    hc,hc',dotProduct_comm (bvec C) (U C),h₁,h₂,norm_U C hC,
    show bvec C ⬝ᵥ bvec C = usq C from rfl]
  simp only [height,H0,X0,Y0,Z0,c0,xx]
  ring

private lemma positive_nonzero (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hb : Bounds (X - sqr E) C) (hu : 0 < usq C) : 0 < objective X C (7/8) := by
  let P := X - sqr E
  let s : ℝ := 7/8
  let H := height s (xx C) (usq C/6) (mm C) (ell P C) (enn P C)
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
  have hres : 0 ≤ usq C * objective X C s - usq C * H - mixed P C s := by
    rw [show usq C * objective X C s - usq C * H - mixed P C s = _ from
      residual_identity X C h hC hu s]
    exact add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hs _) hu.le)
      (sub_nonneg.mpr hb.det_le)) (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (hb.trace_le _ (square_symm X C h hC s))))
  have hf : 0 < usq C * objective X C s := by linarith only [hpos,hres]
  exact pos_of_mul_pos_right hf hu.le

private lemma positive_zero (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hb : Bounds (X - sqr E) C) (hu : usq C = 0) : 0 < objective X C (7/8) := by
  have hv : bvec C = 0 := dotProduct_self_eq_zero.mp hu
  have hU : U C = 0 := dotProduct_self_eq_zero.mp (by rw [norm_U C hC,hu]; norm_num)
  have hg : G C = 0 := by simp [G,hv,hU]
  have h₁ := (scalar_pos _ _ hb).1
  have h₂ := hb.trace_nn _ (square_symm X C h hC (7/8))
  have h₃ := hb.det_le
  simp only [height,H0,X0,mm,ell,enn,hu,div_zero,zero_div,mul_zero,zero_mul,add_zero,sub_zero] at h₁
  rw [complete_square X C h hC (7/8)]
  simp only [hu,hv,hU,hg,mulVec_zero,dotProduct_zero,zero_div,mul_zero,
    add_zero,sub_zero] at h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem positive_form (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hb : Bounds (X - sqr E) C) : 0 < objective X C (7/8) := by
  have hnn : 0 ≤ usq C := by
    rw [← hb.ident]
    exact mul_nonneg hb.mlo (sub_nonneg.mpr hb.xhi)
  rcases hnn.eq_or_lt with hu|hu
  · exact positive_zero X C h hC hb hu.symm
  · exact positive_nonzero X C h hC hb hu

theorem positive {ι : Type} [Fintype ι] (A : Frame ι 3) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (hs : ∑ i, d i = 1) (hb : Balanced A d)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 7/8) :
    0 < objective (T A d) (R A d) s := by
  let t := Real.sqrt (s / (7/8))
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht : t^2 = s / (7/8) := Real.sq_sqrt (by positivity)
  have ht1 : t ≤ 1 := by nlinarith only [ht,hs1]
  have h := positive_form (T A d) (t • R A d) (T_normal A d hb)
    (R_symm A d t) (scaled_bounds A d hd hs hb t ht0 ht1)
  rw [objective_scale,ht,show (7/8:ℝ) * (s / (7/8)) = s by ring] at h
  exact h

#print axioms positive

end RA18.Fourth
