module
public import RA18.SpinBlendShift
public import RA18.SpinBlendCells
public import RA18.SpinVariance
public import RA18.Attainment
@[expose] public section
/-! Positivity through 10/11 for the volume polynomial in three columns. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin.Blend

theorem scalar_cases (P : Op) (C : Mat) (h : Bounds P C)
    (hP : P.IsSymm) (hT : P.trace = 6) :
    Tests (xx C) (usq C / 6) (mm C) (ell P C) (enn P C) := by
  have hl := h.mlo.trans h.mle
  obtain ⟨l,hl₀,hl₁,hl'⟩ := Relax.between_zero_and _ _ hl h.lhi
  obtain ⟨p,hp₀,hp₁,hp'⟩ := Relax.between_zero_and _ _ h.mlo h.mle
  obtain ⟨n,hn₀,hn₁,hn'⟩ := Relax.between_zero_and _ _
    (sub_nonneg.mpr h.nlo) (variance _ _ hP hT h)
  have he : (ell P C)^2 + (6-ell P C)*(ell P C-mm C)*n = enn P C := by
    linarith only [hn']
  have hv := cube (xx C) p l n h.xlo h.xhi hp₀ hp₁ hl₀ hl₁ hn₀ hn₁
  simpa only [← hl',← hp',h.ident,he] using hv

theorem positive_form (X : Op) (C : Mat) (h : Normal X) (hC : C.IsSymm)
    (hb : Bounds (X - sqr E) C) : 0 < objective X C (10/11) :=
  by_cases_of_tests X C h hC hb (scalar_cases _ _ hb (P_symm X h) (tr_k X h))

theorem positive {ι : Type} [Fintype ι] (A : Frame ι 3) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (hs : ∑ i, d i = 1) (hb : Balanced A d)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 10/11) :
    0 < objective (T A d) (R A d) s := by
  let t := Real.sqrt (s / (10/11))
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht : t^2 = s / (10/11) := Real.sq_sqrt (by positivity)
  have ht1 : t ≤ 1 := by nlinarith only [ht,hs1]
  have h := positive_form (T A d) (t • R A d) (T_normal A d hb)
    (R_symm A d t) (scaled_bounds A d hd hs hb t ht0 ht1)
  rw [objective_scale,ht,show (10/11:ℝ) * (s / (10/11)) = s by ring] at h
  exact h

#print axioms positive

end RA18.Fourth.Spin.Blend

namespace RA18
open Fourth

theorem blend_three : Higher.Both 3 (10/11) :=
  from_moments (by norm_num) (fun A d hd hs hb => Spin.Blend.positive A d hd hs hb)

namespace Contact

lemma blend_mass_lower {ι : Type} [Fintype ι] [Nonempty ι] {A : Frame ι 3}
    {w : ι → ℝ} (ha : full A) (hw : ∀ i, 0 < w i) (hf : Feasible A w) :
    10 / 11 < mass w := by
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
    (fun x hx hx' => Spin.Blend.positive _ d hd hd1 hbal x hx (hx'.trans hn))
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

theorem strict_blend : ceilingSq 3 < 11 / 10 := by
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
  have hl' := blend_mass_lower ha.1 hw hf
  rw [he] at hl'
  have hpos := zero_lt_one.trans h
  norm_num at hl'
  field_simp at hl'
  linarith


end Contact

theorem t_blend {n : ℕ} (hn : 3 < n) :
    t 3 n = t (n-3) n ∧ (t 3 n)^2 < (11:ℝ)/10 * n := by
  refine ⟨t_complement (by decide) hn,?_⟩
  have h := (normalized_le (by decide) hn).trans_lt Contact.strict_blend
  exact (div_lt_iff₀ (by exact_mod_cast (by omega : 0 < n) : 0 < (n:ℝ))).mp h

#print axioms blend_three
#print axioms Contact.strict_blend
#print axioms t_blend
end RA18

