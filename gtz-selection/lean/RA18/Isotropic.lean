module
public import RA18.Flat
public import RA18.MassLimit
@[expose] public section

/-! Selection of distinct labels from a positively weighted family of
unit vectors with identity second moment, in every positive dimension. -/
open Matrix Finset
noncomputable section

namespace RA18.Uniform

/-- Select exactly r different labels. The parameter s is the lower bound
on the least eigenvalue multiplied by r. -/
def IsotropicSelection (r : ℕ) (s : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (u : ι → Fin r → ℝ) (w : ι → ℝ),
    (∀ i, u i ⬝ᵥ u i = 1) → (∀ i, 0 < w i) →
    (∑ i, w i • vecMulVec (u i) (u i)) = 1 →
    ∃ e : Fin r ↪ ι, ((∑ j, vecMulVec (u (e j)) (u (e j))) -
      (s / (r:ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef

variable {ι : Type} [Fintype ι] {r : ℕ} {s C : ℝ}

private lemma outer_energy (u : ι → Fin r → ℝ) (w : ι → ℝ) (x : Fin r → ℝ) :
    x ⬝ᵥ ((∑ i, w i • vecMulVec (u i) (u i)) *ᵥ x) =
      ∑ i, w i * (u i ⬝ᵥ x)^2 := by
  rw [sum_mulVec,dotProduct_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mulVec,vecMulVec_mulVec,dotProduct_smul,dotProduct_smul,
    dotProduct_comm x (u i),sq]
  rfl

private lemma outer_bound (u : ι → Fin r → ℝ) (b : ℝ) :
    ((∑ i, vecMulVec (u i) (u i)) -
      b • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef ↔
    ∀ x, b * (x ⬝ᵥ x) ≤ ∑ i, (u i ⬝ᵥ x)^2 := by
  have hs : (∑ i, vecMulVec (u i) (u i)).PosSemidef :=
    posSemidef_sum _ fun i _ => by simpa using posSemidef_vecMulVec_self_star (u i)
  have hx (x : Fin r → ℝ) :
      x ⬝ᵥ ((∑ i, vecMulVec (u i) (u i)) *ᵥ x) = ∑ i, (u i ⬝ᵥ x)^2 := by
    simpa only [one_smul,one_mul] using outer_energy u (fun _ => 1) x
  rw [posSemidef_iff_dotProduct_mulVec,
    and_iff_right (hs.1.sub (isHermitian_one.smul (star_trivial _)))]
  simp only [star_trivial,sub_mulVec,dotProduct_sub,smul_mulVec,one_mulVec,
    dotProduct_smul,smul_eq_mul,sub_nonneg,hx]

/-- The weighted theorem in one rank suffices at that same rank. -/
theorem isotropic_of_mass (hr : 0 < r) (hs : 0 ≤ s) (hm : Higher.Mass r s) :
    IsotropicSelection r s := by
  intro ι inst u w hu hw he
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have ht : (∑ i, w i) = (r:ℝ) := by
    simpa [trace_sum,trace_smul,trace_vecMulVec,hu] using congrArg Matrix.trace he
  have henergy (x : Fin r → ℝ) : ∑ i, w i * (u i ⬝ᵥ x)^2 = x ⬝ᵥ x := by
    rw [← outer_energy u w,he,one_mulVec]
  have hw' (i : ι) : w i ≤ 1 := by
    have h := single_le_sum (f := fun j => w j * (u j ⬝ᵥ u i)^2)
      (fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) (mem_univ i)
    simpa only [henergy,hu,one_pow,mul_one] using h
  have hc : r ≤ (univ : Finset ι).card := by
    have h := sum_le_sum (s := univ) fun i _ => hw' i
    rw [ht,sum_const,nsmul_eq_mul,mul_one] at h
    exact_mod_cast h
  let b := s / (r:ℝ)
  have hb : 0 ≤ b := div_nonneg hs hr'.le
  obtain ⟨S,hS,hx⟩ := hm (Matrix.of u) (fun i => b * w i)
    (fun i => mul_nonneg hb (hw i).le)
    (by rw [← mul_sum,ht,show b = s / (r:ℝ) from rfl,div_mul_cancel₀ _ hr'.ne'])
  obtain ⟨T,hsub,_,hT⟩ := exists_subsuperset_card_eq (subset_univ S) hS hc
  let e := (equivFinOfCardEq hT).symm
  refine ⟨⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩,
    (outer_bound _ _).mpr (fun x => ?_)⟩
  change b * (x ⬝ᵥ x) ≤ ∑ j, (u (e j) ⬝ᵥ x)^2
  have h := (hx x).trans (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sq_nonneg _)
  change ∑ i, b * w i * (u i ⬝ᵥ x)^2 ≤ ∑ i ∈ T, (u i ⬝ᵥ x)^2 at h
  simp only [mul_assoc,← mul_sum,henergy] at h
  rw [← all_count (fun i x => u i ⬝ᵥ x) x _ (e := e)] at h
  exact h

/-- Apply the assertion for unit vectors to a frame with constant diagonal. -/
theorem flat_of_isotropic (hc : 0 < C)
    (h : ∀ k : ℕ, 0 < k → IsotropicSelection k C⁻¹) : Flat C := by
  intro n r hr hn U ho hd
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hr.trans hn
  let a := Real.sqrt ((n:ℝ)/r)
  let u := fun i => a • U i
  have ha : a^2 = (n:ℝ)/r := Real.sq_sqrt (by positivity)
  have hu (i : Fin n) : u i ⬝ᵥ u i = 1 := by
    have hi : U i ⬝ᵥ U i = (r:ℝ)/n := hd i
    unfold u
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,← sq,ha,hi]
    field_simp
  have he : ∑ i, ((r:ℝ)/n) • vecMulVec (u i) (u i) = 1 := by
    rw [← show Uᵀ * U = 1 from ho]
    ext j k
    simp only [Matrix.sum_apply,Matrix.smul_apply,u,vecMulVec_apply,Pi.smul_apply,
      smul_eq_mul,Matrix.mul_apply,transpose_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [show (r:ℝ)/n * (a * U i j * (a * U i k)) =
      (r:ℝ)/n * a^2 * (U i j * U i k) by ring,ha]
    field_simp
  obtain ⟨e,hs⟩ := h r hr u (fun _ => (r:ℝ)/n) hu (fun _ => by positivity) he
  refine ⟨e,fun x => ?_⟩
  have hx := (outer_bound _ _).mp hs x
  simp only [u,smul_dotProduct,smul_eq_mul,mul_pow,ha,← mul_sum] at hx
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at hx
  have hh := (div_le_div_iff_of_pos_right hr').mp hx
  rw [mul_assoc]
  apply (inv_mul_le_iff₀ hc).mp
  simp only [sq] at hh
  exact hh

private lemma mass_of_bound (hc : 0 < C) (h : Bound C) (hr : 0 < r) :
    Higher.Mass r C⁻¹ := by
  have hp := inv_pos.mpr hc
  apply (mass_iff hr hp.le).mpr
  apply le_of_uniform_mass hr hp
  intro n hn U ho
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hr.trans hn
  obtain ⟨e,he⟩ := h n r hr hn U ho
  refine ⟨univ.map e,by simp,fun x => ?_⟩
  rw [← mul_sum,sum_map]
  have h' := (inv_mul_le_iff₀ (mul_pos hc hn')).mpr (he x)
  rw [← norm_eq ho x,mul_inv,← div_eq_mul_inv] at h'
  simp only [dotProduct,← sq] at h'
  exact h'

theorem isotropic_bound_iff (hc : 1 ≤ C) :
    Bound C ↔ ∀ r : ℕ, 0 < r → IsotropicSelection r C⁻¹ := by
  have hp := zero_lt_one.trans_le hc
  exact ⟨fun h r hr => isotropic_of_mass hr (inv_pos.mpr hp).le (mass_of_bound hp h hr),
    fun h => (uniform_iff hc).mpr (flat_of_isotropic hp h)⟩

theorem isotropic_iff :
    Conjecture ↔ ∀ r : ℕ, 0 < r → IsotropicSelection r 1 := by
  simpa only [inv_one] using all_iff.trans (isotropic_bound_iff (C := 1) le_rfl)

/-- The number of labels in the isotropic test can be bounded by the
dimension of the real symmetric matrices. Compression deletes labels
and changes their weights, leaving all retained unit vectors fixed. -/
theorem isotropic_sparse_iff : Conjecture ↔
    ∀ r : ℕ, 0 < r → ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ Higher.count r →
      ∀ (u : ι → Fin r → ℝ) (w : ι → ℝ),
        (∀ i, u i ⬝ᵥ u i = 1) → (∀ i, 0 < w i) →
        (∑ i, w i • vecMulVec (u i) (u i)) = 1 →
        ∃ e : Fin r ↪ ι, ((∑ j, vecMulVec (u (e j)) (u (e j))) -
          (1 / (r:ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef := by
  rw [isotropic_iff]
  refine ⟨fun h r hr _ _ _ => h r hr, ?_⟩
  intro h r hr ι inst u w hu hw he
  classical
  obtain ⟨T,v,_,hc,hv,_,hg⟩ := RA18.compress
    (fun i j => products (u i) (Higher.tag r j)) univ w (fun i _ => (hw i).le)
  let S := T.filter (fun i => 0 < v i)
  have hsub : S ⊆ T := filter_subset _ _
  have hsize : Fintype.card S ≤ Higher.count r := by
    rw [Fintype.card_coe]
    exact (card_le_card hsub).trans hc
  have hcov : (∑ i : S, v i • vecMulVec (u i) (u i)) = 1 := by
    rw [← he, S.sum_coe_sort (fun i => v i • vecMulVec (u i) (u i))]
    ext j k
    simp only [Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul]
    have hh := hg ((Higher.tag r).symm s(j,k))
    simp only [Equiv.apply_symm_apply] at hh
    apply Eq.trans _ hh
    refine sum_subset hsub fun i hi hu' => ?_
    have hz := (hv i hi).eq_or_lt.resolve_right (fun hp => hu' (mem_filter.mpr ⟨hi,hp⟩))
    rw [← hz,zero_mul]
  obtain ⟨e,hs⟩ := h r hr hsize (fun i : S => u i) (fun i : S => v i)
    (fun i => hu _) (fun i => (mem_filter.mp i.property).2) hcov
  exact ⟨⟨fun j => (e j).val, Subtype.val_injective.comp e.injective⟩,hs⟩

#print axioms isotropic_sparse_iff
#print axioms isotropic_of_mass
#print axioms isotropic_bound_iff
#print axioms isotropic_iff
end RA18.Uniform
