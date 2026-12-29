import TR05.Pole

/-! Quantitative volume estimates, including the loss on the exceptional set. -/
noncomputable section
set_option autoImplicit false
open scoped NNReal ENNReal Topology MeasureTheory
open MeasureTheory NLA.Statements.TR06 NLA.Proofs.TR06 Filter Set Metric
namespace TR05
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {F : ℝ × Y → Tensor n ℝ} {y₀ : Y}

/-- Every measurable piece of a sufficiently small chart has at least this
fraction of its parameter volume in the ambient Hausdorff measure. -/
theorem local_volume (hdim : Module.finrank ℝ (ℝ × Y) = ManifoldDimension n r)
    (hd : ContDiffAt ℝ 1 F (0,y₀)) (hi : Function.Injective (fderiv ℝ F (0,y₀))) :
    ∃ (c : ℝ), 0 < c ∧ ∃ U ∈ 𝓝 ((0 : ℝ),y₀), ∀ S ⊆ U, MeasurableSet S →
      ENNReal.ofReal c * volume S ≤ μHE[ManifoldDimension n r] (F '' S) := by
  let E := WithLp 2 (ℝ × Y)
  let L := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Y
  let x : E := L.symm (0,y₀)
  let A := (fderiv ℝ F (0,y₀)).comp L.toContinuousLinearMap
  have hiA : Function.Injective A := hi.comp L.injective
  have hej : A.toLinearMap.normDet ≠ 0 :=
    ((A.toLinearMap.normDet_ne_zero_tfae).out 2 1).mp (LinearMap.ker_eq_bot.mpr hiA)
  have hj : 0 < A.toLinearMap.normDet :=
    lt_of_le_of_ne A.toLinearMap.normDet_nonneg (Ne.symm hej)
  let b : ℝ≥0 := ⟨A.toLinearMap.normDet / 2, (half_pos hj).le⟩
  have hbj : (b : ℝ≥0∞) < ENNReal.ofReal A.toLinearMap.normDet := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hj).mpr (half_lt_self hj)
  obtain ⟨δ,hL,hδ⟩ := ((NLA.TR06.Area.mul_le_euclidean_image_of_lt_normDet
    A hiA hbj).and self_mem_nhdsWithin).exists
  have hst : HasStrictFDerivAt (F ∘ L) A x := by
    have h := hd.hasStrictFDerivAt_fderiv one_ne_zero
    have he : L x = (0,y₀) := L.apply_symm_apply _
    rw [← he] at h
    have hc := h.comp x L.toContinuousLinearMap.hasStrictFDerivAt
    rw [he] at hc
    exact hc
  obtain ⟨V,hV,hA⟩ := hst.approximates_deriv_on_nhds (Or.inr hδ)
  refine ⟨b,half_pos hj,L.symm ⁻¹' V,L.symm.continuous.continuousAt.preimage_mem_nhds hV,?_⟩
  intro S hS hm
  have hs : L ⁻¹' S ⊆ V := by
    intro z hz
    simpa only [mem_preimage, L.symm_apply_apply] using hS (show L z ∈ S from hz)
  have h := hL _ _ (hA.mono_set hs)
  have heq : (F ∘ L) '' (L ⁻¹' S) = F '' S := by
    rw [Set.image_comp, L.surjective.image_preimage]
  have hvol : volume (L ⁻¹' S) = volume S :=
    (WithLp.volume_preserving_ofLp ℝ Y).measure_preimage hm.nullMeasurableSet
  have hfin : Module.finrank ℝ E = ManifoldDimension n r :=
    L.toLinearEquiv.finrank_eq.trans hdim
  rw [heq,hvol,hfin] at h
  simpa only [ENNReal.ofReal_coe_nnreal] using h

/-- A generic-complex-identifiability consequence for *any* measurable set
of real sums, including sets reaching right up to a cancellation boundary. -/
theorem volume_of_sums (hd : 0 < d) (hn : ∀ j, 0 < n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) {S : Set (Tensor n ℝ)}
    (hS : ∀ A ∈ S, ∃ a : Fin r → Tensor n ℝ, Decomposition A a) :
    InducedVolume n r S = μHE[ManifoldDimension n r] S := by
  have hgen := (Model.generic_iff (d := d) (n := n) (r := r)).mp hg
  have hfull := AlgebraicLocus.generic_smoothRegular_full_measure hd hn hr hgen
  obtain ⟨p,hp,_,hgood,_⟩ := AlgebraicLocus.generic_smooth_regular_good_polynomial hd hn hr hgen
  have hnull := AlgebraicLocus.decomposable_bad_hausdorff_null p hp
  rw [Model.inducedVolume_eq_tensorVolume ⟨0,hd⟩ hfull,NLA.TR06.tensorVolume,
    Measure.restrict_apply' (NLA.TR06.measurableSet_identifiableRealSet d n r)]
  apply le_antisymm (measure_mono inter_subset_left)
  change μHE[NLA.TR06.expectedDimension d n r] S ≤ _
  rw [← measure_diff_null (s := S) hnull]
  apply measure_mono
  rintro A ⟨hA,hout⟩
  obtain ⟨a,ha⟩ := hS A hA
  have hda := (Model.decomposes_iff A a).mp ha
  exact ⟨hA,hgood A (fun hz => hout ⟨⟨a,hda⟩,hz⟩) ⟨a,hda⟩⟩

end TR05
