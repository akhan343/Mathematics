module
public import RA18.Relaxed
public import RA18.ShiftBernstein
public import RA18.Attainment
@[expose] public section
/-! Apply the shifted operator to the original cubic through 43/49. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Shift

open Relax (rad between_zero_and shifted shifted_symm mixed mixed_sq)

theorem scalar_pos (P : Op) (C : Mat) (h : Bounds P C) :
    let x := xx C
    let y := usq C / 6
    let m := mm C
    let L := ell P C
    let N := enn P C
    0 < altitude (43/49) x y m L N ∧
    rad (43/49) x y m L N < (altitude (43/49) x y m L N)^2 := by
  have hl := h.mlo.trans h.mle
  obtain ⟨l,hl₀,hl₁,hl'⟩ := between_zero_and _ _ hl h.lhi
  obtain ⟨p,hp₀,hp₁,hp'⟩ := between_zero_and _ _ h.mlo h.mle
  obtain ⟨n,hn₀,hn₁,hn'⟩ := between_zero_and (enn P C - (ell P C)^2)
    (ell P C * (3-ell P C)) (sub_nonneg.mpr h.nlo) (by linarith only [h.nhi])
  have he : (ell P C)^2 + ell P C * (3-ell P C) * n = enn P C := by linarith only [hn']
  have hv := cube_pos (xx C) p l n h.xlo h.xhi hp₀ hp₁ hl₀ hl₁ hn₀ hn₁
  simp only [objH,objD,← hl',← hp',h.ident,he,sub_pos] at hv
  exact hv

private lemma residual (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hu : 0 < usq C) (s : ℝ) :
    let P := X - sqr E
    let Y := shifted P C s
    let u := usq C
    let x := xx C
    let m := mm C
    u * (objective X C s) -
        u * altitude s x (u/6) m (ell P C) (enn P C) - mixed P C s =
      s^3*u*((x-u/6)^3-C.det^2) + (2/3)*(u*(P*Y*Y).trace -
        m*((Y *ᵥ bvec C) ⬝ᵥ (Y *ᵥ bvec C))) := by
  have hr := Relax.residual_identity X C h hC hu s
  simp only [altitude,Relax.altitude] at hr ⊢
  linear_combination hr

private lemma positive_nonzero (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hb : Bounds (X - sqr E) C) (hu : 0 < usq C) :
    0 < objective X C (43/49) := by
  let P := X - sqr E
  let s : ℝ := 43/49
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
  have hres : 0 ≤ usq C * (objective X C s) -
      usq C * H - mixed P C s := by
    rw [show usq C * (objective X C s) -
      usq C * H - mixed P C s = _ from residual X C h hC hu s]
    exact add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hs _) hu.le)
      (sub_nonneg.mpr hb.det_le)) (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (hb.trace_le _ (shifted_symm X C h hC s))))
  have hf : 0 < usq C * (objective X C s) := by
    linarith only [hpos,hres]
  exact pos_of_mul_pos_right hf hu.le

private lemma positive_zero (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hb : Bounds (X - sqr E) C) (hu : usq C = 0) :
    0 < objective X C (43/49) := by
  have hv : bvec C = 0 := dotProduct_self_eq_zero.mp hu
  have hU : U C = 0 := dotProduct_self_eq_zero.mp (by rw [norm_U C hC,hu]; norm_num)
  have hg : G C = 0 := by simp [G,hv,hU]
  have h₁ := (scalar_pos _ _ hb).1
  have h₂ := hb.trace_nn _ (square_symm X C h hC (43/49))
  have h₃ := hb.det_le
  simp only [altitude,height,H0,X0,mm,ell,enn,hu,div_zero,zero_div,mul_zero,zero_mul,add_zero,sub_zero] at h₁
  rw [complete_square X C h hC (43/49)]
  simp only [hu,hv,hU,hg,mulVec_zero,dotProduct_zero,zero_div,mul_zero,
    add_zero,sub_zero] at h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem positive_form (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hb : Bounds (X - sqr E) C) : 0 < objective X C (43/49) := by
  have hnn : 0 ≤ usq C := by
    rw [← hb.ident]
    exact mul_nonneg hb.mlo (sub_nonneg.mpr hb.xhi)
  rcases hnn.eq_or_lt with hu|hu
  · exact positive_zero X C h hC hb hu.symm
  · exact positive_nonzero X C h hC hb hu

theorem positive {ι : Type} [Fintype ι] (A : Frame ι 3) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (hs : ∑ i, d i = 1) (hb : Balanced A d)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 43/49) :
    0 < objective (T A d) (R A d) s := by
  let t := Real.sqrt (s / (43/49))
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht : t^2 = s / (43/49) := Real.sq_sqrt (by positivity)
  have ht1 : t ≤ 1 := by nlinarith only [ht,hs1]
  have h := positive_form (T A d) (t • R A d) (T_normal A d hb)
    (R_symm A d t) (scaled_bounds A d hd hs hb t ht0 ht1)
  rw [objective_scale,ht,show (43/49:ℝ) * (s / (43/49)) = s by ring] at h
  exact h

#print axioms positive

end RA18.Fourth.Shift

namespace RA18
open Fourth

theorem shifted_three : Higher.Both 3 (43/49) :=
  from_moments (by norm_num) (fun A d hd hs hb => Shift.positive A d hd hs hb)

namespace Contact

lemma shifted_mass_lower {ι : Type} [Fintype ι] [Nonempty ι] {A : Frame ι 3}
    {w : ι → ℝ} (ha : full A) (hw : ∀ i, 0 < w i) (hf : Feasible A w) :
    43 / 49 < mass w := by
  by_contra! hn
  let t := ∑ i, w i
  have ht : 0 < t := sum_pos (fun i _ => hw i) univ_nonempty
  let d := fun i => w i / t
  have hd (i) : 0 < d i := div_pos (hw i) ht
  have hd1 : ∑ i, d i = 1 := by
    unfold d
    rw [← Finset.sum_div]
    exact div_self ht.ne'
  obtain ⟨B,hB,hbal⟩ := lewis A ha d hd
  obtain ⟨S,hS,hpd⟩ := selection _ (full_mul A ha B hB) d hd t ht.le
    (fun x hx hx' => Shift.positive _ d hd hd1 hbal x hx (hx'.trans hn))
  obtain ⟨x,hx,he⟩ := hf.2.2 ⟨S,hS⟩
  have hy : B⁻¹ *ᵥ x ≠ 0 := by
    intro h
    have hv := congrArg (B.mulVec) h
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),
        one_mulVec,mulVec_zero] at hv
    exact hx hv
  have hp := hpd.dotProduct_mulVec_pos hy
  have hr (M : Frame ι 3) (z : Fin 3 → ℝ) :
      z ⬝ᵥ (R M d *ᵥ z) = ∑ i, d i * ((M *ᵥ z) i)^2 := by
    rw [R_sum,sum_mulVec,dotProduct_sum]
    apply sum_congr rfl
    intro i _
    rw [Cubic.point,smul_mulVec,vecMulVec_mulVec,dotProduct_smul,dotProduct_smul,
      dotProduct_comm z (M i),sq]
    rfl
  rw [star_trivial,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,Volume.gram_sq,hr,sub_pos] at hp
  have heq (i : ι) : t * d i = w i := by dsimp [d]; field_simp
  apply he.not_gt
  simpa only [sample,cost,mulVec_mulVec,Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),Matrix.mul_one,Finset.mul_sum,← mul_assoc,
    heq] using hp

theorem strict_shifted : ceilingSq 3 < 49 / 43 := by
  rcases (ceiling_ge_one (show 0 < 3 by decide)).eq_or_lt with h|h
  · rw [← h]; norm_num
  have hs := (attainment (r := 3) (by decide)).1
  obtain ⟨m,hm,⟨B,w⟩,⟨ho,hf⟩,he⟩ := Set.mem_iUnion₂.mp hs
  let A : Frame (Fin m) 3 := Matrix.of B
  change mass w = (ceilingSq 3)⁻¹ at he
  have hl := he.trans_lt (inv_lt_one_of_one_lt₀ h)
  obtain ⟨v,hv,ht,hn⟩ := increase (by decide) ho hf hl
  have hs := size_lower A v (fun i => (hv i).le) ht.le hn
  rw [Fintype.card_fin] at hs
  have hm6 : m = 6 := by
    have h6 : m < 7 := mem_range.mp hm
    omega
  have hmin : below 3 m := by
    intro l hl hb
    obtain ⟨j,hj,_,r,k,ι,inst,_,he,hs,_⟩ := reduce_size hb
    omega
  have hc : Fintype.card (Fin m) = m := Fintype.card_fin _
  have hb : window 3 m 3 := Or.inl le_rfl
  obtain ⟨u,hp,hu,ht',hu'⟩ := interior_bad A hmin hc hb v (fun i => (hv i).le) ht.le hn
  have hg := minimal_rigid A hmin hc hb u (fun i => (hp i).le) ht'.le hu'
  have ha : Critical A u :=
    ⟨ortho_full ho,spherical_of_rigid hg,rigid_independent hg,hu'⟩
  have hw := positive hmin hc le_rfl (by omega) hp hu ht' ha hf hl
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have hl' := shifted_mass_lower ha.1 hw hf
  rw [he] at hl'
  have hpos := zero_lt_one.trans h
  norm_num at hl'
  field_simp at hl'
  linarith


end Contact

theorem t_shifted {n : ℕ} (hn : 3 < n) :
    t 3 n = t (n-3) n ∧ (t 3 n)^2 < (49:ℝ)/43 * n := by
  refine ⟨t_complement (by decide) hn,?_⟩
  have h := (normalized_le (by decide) hn).trans_lt Contact.strict_shifted
  exact (div_lt_iff₀ (by exact_mod_cast (by omega : 0 < n) : 0 < (n:ℝ))).mp h

#print axioms shifted_three
#print axioms Contact.strict_shifted
#print axioms t_shifted
end RA18
