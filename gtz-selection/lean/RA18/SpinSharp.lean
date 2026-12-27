module
public import RA18.SpinSharpVolume
public import RA18.SpinSharpContact
@[expose] public section
/-! The attained rank-three constant strictly improves on the volume threshold. -/
open Matrix Finset
noncomputable section
namespace RA18
open Fourth
open Fourth.Spin.Sharp (cut cut_lt_one cut_pos cut_spec)

namespace Contact
variable {ι : Type} [Fintype ι]

private lemma transfer (A : Frame ι 3) (B : Mat) (hB : B.det ≠ 0) (w : ι → ℝ)
    (hf : Feasible A w) : Feasible (A*B) w := by
  refine ⟨hf.1,hf.2.1,?_⟩
  intro S
  obtain ⟨x,hx,he⟩ := hf.2.2 S
  have hi : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  refine ⟨B⁻¹ *ᵥ x,?_,?_⟩
  · intro h
    have hv := congrArg B.mulVec h
    rw [mulVec_mulVec,mul_nonsing_inv _ hi,one_mulVec,mulVec_zero] at hv
    exact hx hv
  simpa only [sample,cost,mulVec_mulVec,Matrix.mul_assoc,mul_nonsing_inv _ hi,Matrix.mul_one]
    using he

private lemma endpoint_forbids (A : Frame ι 3) (ha : full A) (w d : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hd : ∀ i, 0 < d i) (hs : ∑ i, d i = 1)
    (he : ∀ i, mass w * d i = w i) (hf : Feasible A w)
    (hb : Balanced A d) (h6 : Fintype.card ι = 6)
    (hm : mass w = cut) (hc : ceilingSq 3 * mass w ≤ 1)
    (ho : objective (T A d) (R A d) cut = 0) : False := by
  classical
  obtain ⟨hr,hT⟩ := (Spin.Sharp.endpoint A d hd hs hb).2.mp ho
  have hx : xx (R A d) = 1 := by rw [hr]; norm_num [xx,mean,trace,Fin.sum_univ_three]
  have hl := (Spin.Sharp.lengths A d hd hs hb hx).1
  have hp := (Spin.Sharp.equiangular A d hd hs hl hr hT h6).2
  obtain ⟨S,hS,hcov⟩ :=
    weighted_of_ceiling (by decide) A ha (by omega) w (fun i => (hw i).le) hc
  obtain ⟨B,hSB,_,hB⟩ := exists_subsuperset_card_eq (subset_univ S) hS
    (by rw [card_univ]; omega)
  have hsel : Covers A w ⟨B,hB⟩ := fun x => (hcov x).trans
    (sum_le_sum_of_subset_of_nonneg hSB (fun _ _ _ => sq_nonneg _))
  obtain ⟨v,hv,hn⟩ := hf.2.2 ⟨B,hB⟩
  have hg := annihilate ⟨B,hB⟩ hsel v (le_antisymm hn (hsel v))
  have ht : target A w = cut • (1 : Mat) := by
    rw [← hr,← hm,R_sum,target,Finset.smul_sum]
    exact sum_congr rfl fun i _ => by rw [smul_smul,he]; rfl
  rw [ht,smul_mulVec,one_mulVec] at hg
  exact Spin.Sharp.no_contact A hl hp cut (by linarith only [cut_spec.1])
    cut_lt_one.le B hB v hv hg

lemma sharp_mass_lower [Nonempty ι] {A : Frame ι 3} {w : ι → ℝ}
    (ha : full A) (hw : ∀ i, 0 < w i) (hf : Feasible A w)
    (h6 : Fintype.card ι = 6) (hc : ceilingSq 3 * mass w ≤ 1) :
    cut < mass w := by
  by_contra! hn
  let t := mass w
  have ht : 0 < t := sum_pos (fun i _ => hw i) univ_nonempty
  let d := fun i => w i / t
  have hd (i) : 0 < d i := div_pos (hw i) ht
  have hd1 : ∑ i, d i = 1 := by
    unfold d
    rw [← Finset.sum_div]
    exact div_self ht.ne'
  have he (i : ι) : t * d i = w i := by dsimp [d]; field_simp
  obtain ⟨B,hB,hbal⟩ := lewis A ha d hd
  let D := A * B
  have hD := full_mul A ha B hB
  have hF := transfer A B hB w hf
  have hpos (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ t) :
      0 < objective (T D d) (R D d) s := by
    rcases (hs'.trans hn).lt_or_eq with h|h
    · exact Spin.Sharp.positive D d hd hd1 hbal s hs h
    rw [h]
    have eq : t = cut := le_antisymm hn (h ▸ hs')
    apply lt_of_le_of_ne (Spin.Sharp.endpoint D d hd hd1 hbal).1
    exact fun h₀ => endpoint_forbids D hD w d hw hd hd1 he hF hbal h6 eq hc h₀.symm
  obtain ⟨S,hS,hpd⟩ := selection D hD d hd t ht.le hpos
  obtain ⟨x,hx,hx'⟩ := hF.2.2 ⟨S,hS⟩
  have hp := hpd.dotProduct_mulVec_pos hx
  have hr : t • R D d = target D w := by
    rw [R_sum,target,Finset.smul_sum]
    exact sum_congr rfl fun i _ => by rw [smul_smul,he]; rfl
  rw [star_trivial,sub_mulVec,dotProduct_sub,hr,target_value,Volume.gram_sq,sub_pos] at hp
  exact hx'.not_gt hp

theorem strict_sharp : ceilingSq 3 < cut⁻¹ := by
  rcases (ceiling_ge_one (show 0 < 3 by decide)).eq_or_lt with h|h
  · rw [← h]; exact one_lt_inv₀ cut_pos |>.mpr cut_lt_one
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
  have hpos := zero_lt_one.trans h
  have hl' := sharp_mass_lower ha.1 hw hf (hc.trans hm6)
    (by rw [he,mul_inv_cancel₀ hpos.ne'])
  rw [he] at hl'
  have he' := (inv_lt_inv₀ (inv_pos.mpr hpos) cut_pos).mpr hl'
  rwa [inv_inv] at he'

end Contact

theorem sharp_three : Higher.Both 3 cut := by
  have hc : ceilingSq 3 * cut ≤ 1 :=
    (mul_le_mul_of_nonneg_right Contact.strict_sharp.le cut_pos.le).trans
      (inv_mul_cancel₀ cut_pos.ne').le
  have hh : Higher.Mass 3 cut := mass_of_le (by decide : 0 < 3) cut_pos.le hc
  have hc2 : Higher.CoMass 2 1 := by
    intro ι _ r A hn w hw hs
    exact small A univ (by rw [card_univ,hn]) w (fun i _ => hw i) hs
  exact ⟨hh,Higher.dual_step hc2 cut_lt_one le_rfl hh⟩

theorem t_sharp {n : ℕ} (hn : 3 < n) :
    t 3 n = t (n-3) n ∧ (t 3 n)^2 < cut⁻¹ * n := by
  refine ⟨t_complement (by decide) hn,?_⟩
  have h := (normalized_le (by decide) hn).trans_lt Contact.strict_sharp
  exact (div_lt_iff₀ (by exact_mod_cast (by omega : 0 < n) : 0 < (n:ℝ))).mp h

#print axioms Contact.strict_sharp
#print axioms sharp_three
#print axioms t_sharp
end RA18
