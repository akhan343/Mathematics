module
public import RA18.SpinBeyondSelect
@[expose] public section
/-! A uniform rank-three estimate strictly beyond the cubic moment barrier. -/
open Matrix Finset
noncomputable section
namespace RA18
open Fourth

namespace Contact
variable {ι : Type} [Fintype ι]

private lemma beyond_transfer (A : Frame ι 3) (B : Mat) (hB : B.det ≠ 0) (w : ι → ℝ)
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

lemma beyond_mass_lower [Nonempty ι] {A : Frame ι 3} {w : ι → ℝ}
    (ha : full A) (hw : ∀ i, 0 < w i) (hf : Feasible A w)
    (h6 : Fintype.card ι = 6) : 61/67 < mass w := by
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
  have hF := beyond_transfer A B hB w hf
  have hpos (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ t) :
      0 < objective (T D d) (R D d) s := by
    by_contra! h
    obtain ⟨hx,hv⟩ := Spin.Sharp.stability D d hd hd1 hbal s hs (hs'.trans hn) h
    exact Spin.Sharp.impossible D d w hd hd1 hbal h6 hx hv he hn hF
  obtain ⟨S,hS,hpd⟩ := selection D hD d hd t ht.le hpos
  obtain ⟨x,hx,hx'⟩ := hF.2.2 ⟨S,hS⟩
  have hp := hpd.dotProduct_mulVec_pos hx
  have hr : t • R D d = target D w := by
    rw [R_sum,target,Finset.smul_sum]
    exact sum_congr rfl fun i _ => by rw [smul_smul,he]; rfl
  rw [star_trivial,sub_mulVec,dotProduct_sub,hr,target_value,Volume.gram_sq,sub_pos] at hp
  exact hx'.not_gt hp

theorem strict_beyond : ceilingSq 3 < 67/61 := by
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
  have hpos := zero_lt_one.trans h
  have hl' := beyond_mass_lower ha.1 hw hf (hc.trans hm6)
  rw [he] at hl'
  have he' := (inv_lt_inv₀ (inv_pos.mpr hpos) (by norm_num : (0:ℝ) < 61/67)).mpr hl'
  simpa only [inv_inv,inv_div] using he'

end Contact

theorem beyond_three : Higher.Both 3 (61/67) := by
  have hc : ceilingSq 3 * (61/67) ≤ 1 := by
    linarith only [Contact.strict_beyond]
  have hh : Higher.Mass 3 (61/67) := mass_of_le (by decide : 0 < 3) (by norm_num) hc
  have hc2 : Higher.CoMass 2 1 := by
    intro ι _ r A hn w hw hs
    exact small A univ (by rw [card_univ,hn]) w (fun i _ => hw i) hs
  exact ⟨hh,Higher.dual_step hc2 (by norm_num) le_rfl hh⟩

theorem t_beyond {n : ℕ} (hn : 3 < n) :
    t 3 n = t (n-3) n ∧ (t 3 n)^2 < (67/61) * n := by
  refine ⟨t_complement (by decide) hn,?_⟩
  have h := (normalized_le (by decide) hn).trans_lt Contact.strict_beyond
  exact (div_lt_iff₀ (by exact_mod_cast (by omega : 0 < n) : 0 < (n:ℝ))).mp h

#print axioms Contact.strict_beyond
#print axioms beyond_three
#print axioms t_beyond
end RA18
