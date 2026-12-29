import TR05.Upstream.Fibers
/- Adaptation of OpenProblemsInNLA TR-06. Original notices below.
See lean/NOTICE.md for source and modifications. -/
set_option linter.all false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 2048

-- NLA.TR06.LinearNorm
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants

Department of Computing and Mathematical Sciences, California Institute of
Technology. Original mathematical proof: Matthew J. Colbrook.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace NLA.TR06

/-- The chart derivative ratio is the operator norm on the input tangent range
with its induced Frobenius norm. No numerical certificate is needed. -/
theorem derivativeRatio_eq_operatorNorm {d : ℕ} {n : Fin d → ℕ} {r k : ℕ}
    (dφ : EuclideanSpace ℝ (Fin k) →L[ℝ] Tensor ℝ d n)
    (dg : EuclideanSpace ℝ (Fin k) →L[ℝ] AngularOutput d n r)
    (hinj : Function.Injective dφ) :
    derivativeRatio dφ dg = ENNReal.ofReal ‖inducedDerivative dφ dg hinj‖ := by
  let e := LinearEquiv.ofInjective dφ.toLinearMap hinj
  let T := inducedDerivative dφ dg hinj
  have hT (v : EuclideanSpace ℝ (Fin k)) : T (e v) = dg v := by
    simp [T, inducedDerivative, e]
  have he_norm (v : EuclideanSpace ℝ (Fin k)) : ‖e v‖ = ‖dφ v‖ := rfl
  have hupper : derivativeRatio dφ dg ≤ ENNReal.ofReal ‖T‖ := by
    unfold derivativeRatio
    refine iSup_le fun v => ?_
    simpa only [hT, he_norm] using
      ENNReal.ofReal_le_ofReal (T.ratio_le_opNorm (e v))
  have hfinite : derivativeRatio dφ dg ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  apply le_antisymm hupper
  apply (ENNReal.ofReal_le_iff_le_toReal hfinite).2
  apply T.opNorm_le_bound ENNReal.toReal_nonneg
  intro w
  obtain ⟨v, rfl⟩ := e.surjective w
  by_cases hzero : e v = 0
  · simp [hzero]
  · have hpos : 0 < ‖e v‖ := norm_pos_iff.mpr hzero
    have hratio : ‖T (e v)‖ / ‖e v‖ ≤ (derivativeRatio dφ dg).toReal := by
      simpa only [hT, he_norm] using
        (ENNReal.ofReal_le_iff_le_toReal hfinite).1
          (le_iSup (fun z : EuclideanSpace ℝ (Fin k) =>
            ENNReal.ofReal (‖dg z‖ / ‖dφ z‖)) v)
    exact (div_le_iff₀ hpos).1 hratio

end NLA.TR06


end
end

-- NLA.TR06.SourceBridge
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants

Department of Computing and Mathematical Sciences, California Institute of
Technology. Original mathematical proof: Matthew J. Colbrook.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal
namespace NLA.TR06

variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- Forget only differentiability orders above one; every mathematical map,
chart, decomposition, metric and derivative remains identical. -/
def SmoothDecompositionChart.toC1 (c : SmoothDecompositionChart d n r) :
    DecompositionChart d n r where
  chart := c.chart
  summands := c.summands
  decomposes := c.decomposes
  input_smooth := c.input_smooth.of_le (by simp)
  summands_smooth := fun i => (c.summands_smooth i).of_le (by simp)
  output_smooth := c.output_smooth.of_le (by simp)
  input_injective_derivative := c.input_injective_derivative

/-- Every genuinely smooth decomposition chart is also a valid C1 chart. -/
theorem smoothRegularSet_subset_regularSet :
    smoothRegularSet d n r ⊆ regularSet d n r := by
  rintro A ⟨c, u, hu, heq⟩
  exact ⟨c.toC1, u, hu, heq⟩

/-- Each actual smooth inverse branch has the same angular derivative norm
as the intrinsic order-free metric slope. -/
theorem smooth_chart_operatorNorm_eq_angularSlope
    (c : SmoothDecompositionChart d n r)
    (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))) (hu : u ∈ c.chart.source) :
    ENNReal.ofReal ‖inducedDerivative
      (fderiv ℝ (fun v => (c.chart v).val) u)
      (fderiv ℝ (fun v => normalizedTuple (c.summands v)) u)
      (c.input_injective_derivative u hu)‖ = angularSlope r (c.chart u).val := by
  rw [← derivativeRatio_eq_operatorNorm]
  exact (angularSlope_eq_chart_derivative c.toC1 u hu).symm

/-- Taking the supremum over all smooth branches cannot increase the slope.
At points without branches the source convention contributes zero. -/
theorem sourceAngular_le_angularSlope (A : Tensor ℝ d n) :
    sourceAngular d n r A ≤ angularSlope r A := by
  unfold sourceAngular
  refine iSup_le fun c => iSup_le fun u => iSup_le fun hu => iSup_le fun heq => ?_
  rw [smooth_chart_operatorNorm_eq_angularSlope c u hu, heq]

/-- Exact source/metric correspondence on the actual smooth inverse locus.
The separate full-measure theorem is still required before using this as an
a.e. source-volume statement. -/
theorem sourceAngular_eq_angularSlope_on_smoothRegularSet {A : Tensor ℝ d n}
    (hA : A ∈ smoothRegularSet d n r) : sourceAngular d n r A = angularSlope r A := by
  apply le_antisymm (sourceAngular_le_angularSlope A)
  rcases hA with ⟨c, u, hu, heq⟩
  rw [← heq, ← smooth_chart_operatorNorm_eq_angularSlope c u hu]
  exact le_iSup_of_le c (le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le rfl le_rfl)))

end NLA.TR06

end
end

-- NLA.Proofs.TR06.ModelAngular
section

/-! Exact equality between the frozen intrinsic tangent supremum and the
retained order-free metric slope, at every actual smooth chart point. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.Model
open scoped BigOperators Topology ENNReal
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

theorem angularProductVariation_perm (a v : Fin r → NLA.TR06.Tensor ℝ d n)
    (σ : Equiv.Perm (Fin r)) :
    NLA.Statements.TR06.AngularProductVariation (a ∘ σ) (v ∘ σ) =
      NLA.TR06.permuteAngular σ (NLA.Statements.TR06.AngularProductVariation a v) := rfl

theorem norm_angularProductVariation_perm (a v : Fin r → NLA.TR06.Tensor ℝ d n)
    (σ : Equiv.Perm (Fin r)) :
    ‖NLA.Statements.TR06.AngularProductVariation (a ∘ σ) (v ∘ σ)‖ =
      ‖NLA.Statements.TR06.AngularProductVariation a v‖ := by
  rw [angularProductVariation_perm]
  exact (NLA.TR06.permuteAngular σ).norm_map _

theorem angularCondition_eq_chart_derivative (c : NLA.TR06.SmoothDecompositionChart d n r)
    (j₀ : Fin d) (u : EuclideanSpace ℝ (Fin (NLA.TR06.expectedDimension d n r)))
    (hu : u ∈ c.chart.source) :
    NLA.Statements.TR06.AngularCondition r (c.chart u).val =
      NLA.TR06.derivativeRatio (fderiv ℝ (fun y => (c.chart y).val) u)
        (fderiv ℝ (fun y => NLA.TR06.normalizedTuple (c.summands y)) u) := by
  classical
  have hdec := (decomposes_iff _ _).mpr (c.decomposes u hu)
  have hident := (identifiable_iff _).mpr (c.chart u).property.2
  apply le_antisymm
  · apply sSup_le
    rintro z ⟨a,v,ha,hv,hne,rfl⟩
    obtain ⟨σ,hσ⟩ := hident (c.summands u) a hdec ha
    have haeq : c.summands u = a ∘ σ := funext hσ
    have hperm : ∀ i, NLA.Statements.TR06.RankOneTangent (c.summands u i) ((v ∘ σ) i) := by
      intro i
      rw [hσ i]
      exact hv (σ i)
    obtain ⟨w,hw⟩ := (chart_tangent_range c j₀ u hu (v ∘ σ)).mp hperm
    have hinput : fderiv ℝ (fun y => (c.chart y).val) u w = ∑ i, v i := by
      rw [chart_input_derivative_sum c u w hu]
      simp_rw [hw]
      exact Equiv.sum_comp σ v
    have houtput : fderiv ℝ (fun y => NLA.TR06.normalizedTuple (c.summands y)) u w =
        NLA.Statements.TR06.AngularProductVariation (c.summands u) (v ∘ σ) := by
      rw [chart_output_derivative c u w hu]
      congr 1
      exact funext hw
    have hnorm : ‖NLA.Statements.TR06.AngularProductVariation (c.summands u) (v ∘ σ)‖ =
        ‖NLA.Statements.TR06.AngularProductVariation a v‖ := by
      rw [haeq]
      exact norm_angularProductVariation_perm a v σ
    calc
      _ = ENNReal.ofReal (‖fderiv ℝ (fun y => NLA.TR06.normalizedTuple (c.summands y)) u w‖ /
          ‖fderiv ℝ (fun y => (c.chart y).val) u w‖) := by rw [hinput,houtput,hnorm]
      _ ≤ _ := le_iSup (fun w => ENNReal.ofReal
        (‖fderiv ℝ (fun y => NLA.TR06.normalizedTuple (c.summands y)) u w‖ /
          ‖fderiv ℝ (fun y => (c.chart y).val) u w‖)) w
  · apply iSup_le
    intro w
    by_cases hz : fderiv ℝ (fun y => (c.chart y).val) u w = 0
    · have hw : w=0 := c.input_injective_derivative u hu (by simpa only [map_zero] using hz)
      simp only [hw,map_zero,norm_zero,zero_div,ENNReal.ofReal_zero]
      exact bot_le
    · let v := fun i => fderiv ℝ (fun y => c.summands y i) u w
      have hv : ∀ i, NLA.Statements.TR06.RankOneTangent (c.summands u i) (v i) :=
        (chart_tangent_range c j₀ u hu v).mpr ⟨w,fun _ => rfl⟩
      have hsum : (∑ i, v i) = fderiv ℝ (fun y => (c.chart y).val) u w :=
        (chart_input_derivative_sum c u w hu).symm
      apply le_sSup
      refine ⟨c.summands u,v,hdec,hv,?_,?_⟩
      · rwa [hsum]
      · rw [hsum,chart_output_derivative c u w hu]

theorem angularCondition_eq_angularSlope_at_chart (c : NLA.TR06.SmoothDecompositionChart d n r)
    (j₀ : Fin d) (u : EuclideanSpace ℝ (Fin (NLA.TR06.expectedDimension d n r)))
    (hu : u ∈ c.chart.source) :
    NLA.Statements.TR06.AngularCondition r (c.chart u).val =
      NLA.TR06.angularSlope r (c.chart u).val := by
  rw [angularCondition_eq_chart_derivative c j₀ u hu]
  exact (NLA.TR06.angularSlope_eq_chart_derivative c.toC1 u hu).symm

theorem angularCondition_eq_angularSlope_on_smoothRegular (j₀ : Fin d)
    (A : NLA.TR06.Tensor ℝ d n) (hA : A ∈ NLA.TR06.smoothRegularSet d n r) :
    NLA.Statements.TR06.AngularCondition r A = NLA.TR06.angularSlope r A := by
  obtain ⟨c,u,hu,rfl⟩ := hA
  exact angularCondition_eq_angularSlope_at_chart c j₀ u hu

theorem angularCondition_eq_sourceAngular_on_smoothRegular (j₀ : Fin d)
    (A : NLA.TR06.Tensor ℝ d n) (hA : A ∈ NLA.TR06.smoothRegularSet d n r) :
    NLA.Statements.TR06.AngularCondition r A = NLA.TR06.sourceAngular d n r A := by
  rw [angularCondition_eq_angularSlope_on_smoothRegular j₀ A hA,
    NLA.TR06.sourceAngular_eq_angularSlope_on_smoothRegularSet hA]

end NLA.Proofs.TR06.Model

end
end

-- NLA.TR06.AngularMeasurability
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants

Department of Computing and Mathematical Sciences, California Institute of
Technology. Original mathematical proof: Matthew J. Colbrook.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal
open Set MeasureTheory Filter Topology
namespace NLA.TR06

variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- Every fixed-direction ratio is continuous on an actual C1 chart source.
The zero tangent direction is handled by the original real zero-division
convention; all nonzero directions have a nonzero input differential. -/
theorem continuousOn_chart_directionalRatio (c : DecompositionChart d n r)
    (v : EuclideanSpace ℝ (Fin (expectedDimension d n r))) :
    ContinuousOn (fun u => ENNReal.ofReal
      (‖fderiv ℝ (fun w => normalizedTuple (c.summands w)) u v‖ /
        ‖fderiv ℝ (fun w => (c.chart w).val) u v‖)) c.chart.source := by
  by_cases hv : v = 0
  · simp only [hv, map_zero, norm_zero, div_zero, ENNReal.ofReal_zero]
    exact continuousOn_const
  · have hinput := c.input_smooth.continuousOn_fderiv_of_isOpen c.chart.open_source le_rfl
    have houtput := c.output_smooth.continuousOn_fderiv_of_isOpen c.chart.open_source le_rfl
    apply ENNReal.continuous_ofReal.comp_continuousOn
    apply (houtput.clm_apply continuousOn_const).norm.div
      (hinput.clm_apply continuousOn_const).norm
    intro u hu
    apply norm_ne_zero_iff.mpr
    intro heq
    apply hv
    apply c.input_injective_derivative u hu
    simpa only [map_zero] using heq

/-- The full derivative-ratio supremum is lower semicontinuous, without
replacing its tangent-vector indexing by an assumed finite or countable set. -/
theorem lowerSemicontinuousOn_chart_derivativeRatio (c : DecompositionChart d n r) :
    LowerSemicontinuousOn (fun u => derivativeRatio
      (fderiv ℝ (fun w => (c.chart w).val) u)
      (fderiv ℝ (fun w => normalizedTuple (c.summands w)) u)) c.chart.source := by
  unfold derivativeRatio
  exact lowerSemicontinuousOn_iSup fun v =>
    (continuousOn_chart_directionalRatio c v).lowerSemicontinuousOn

private theorem lowerSemicontinuousOn_angularSlope_chart_target
    (c : DecompositionChart d n r) :
    LowerSemicontinuousOn (fun A : identifiableRealSet d n r => angularSlope r A.val)
      c.chart.target := by
  have hcomp := (lowerSemicontinuousOn_chart_derivativeRatio c).comp
    c.chart.continuousOn_symm (fun B hB => c.chart.map_target hB)
  intro A hA
  apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hcomp A hA) hA
  filter_upwards [self_mem_nhdsWithin] with B hB
  change derivativeRatio
    (fderiv ℝ (fun w => (c.chart w).val) (c.chart.symm B))
    (fderiv ℝ (fun w => normalizedTuple (c.summands w)) (c.chart.symm B)) =
      angularSlope r B.val
  rw [← angularSlope_eq_chart_derivative c (c.chart.symm B) (c.chart.map_target hB),
    c.chart.right_inv hB]

/-- The intrinsic angular slope is lower semicontinuous on the actual C1
regular locus, using an open chart target around each locus point. -/
theorem lowerSemicontinuous_angularSlope_regularSet :
    LowerSemicontinuous (fun A : regularSet d n r => angularSlope r A.val) := by
  let inclusion : regularSet d n r → identifiableRealSet d n r :=
    Set.inclusion regularSet_subset_identifiable
  have hinc : Continuous inclusion := continuous_inclusion _
  intro A
  rcases A.property with ⟨c, u, hu, heq⟩
  have hchart : c.chart u = inclusion A := Subtype.ext heq
  have htarget : inclusion A ∈ c.chart.target := hchart ▸ c.chart.map_source hu
  have hwithin := lowerSemicontinuousOn_angularSlope_chart_target c (inclusion A) htarget
  have hat : LowerSemicontinuousAt
      (fun B : identifiableRealSet d n r => angularSlope r B.val) (inclusion A) := by
    intro b hb
    simpa only [nhdsWithin_eq_nhds.mpr (c.chart.open_target.mem_nhds htarget)] using hwithin b hb
  exact hat.comp hinc.continuousAt

/-- Borel measurability on the regular locus, with its actual subspace Borel
structure and the frozen extended angular-slope definition. -/
theorem measurable_angularSlope_regularSet :
    Measurable (fun A : regularSet d n r => angularSlope r A.val) :=
  lowerSemicontinuous_angularSlope_regularSet.measurable

/-- Angular-slope measurability for the induced-volume candidate restricted
to the actual C1 chart locus. No genericity or full-measure premise is used. -/
theorem aemeasurable_angularSlope_regularVolume (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    AEMeasurable (angularSlope (d := d) (n := n) r) (regularVolume d n r) := by
  exact aemeasurable_restrict_of_measurable_subtype (measurableSet_regularSet d n r)
    measurable_angularSlope_regularSet

end NLA.TR06

end
end

-- NLA.Proofs.TR06.NormalizedGraphAreaJacobian
section

/-! Actual angular slope times input Jacobian is bounded by the genuine
Hilbert graph Jacobian on every constructed graph chart. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.NormalizedGraphArea
open scoped Topology ENNReal
open Set Filter MeasureTheory NLA.TR06 NormalizedGraphCharts
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

private theorem pair_fderiv {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    {a : E → F} {b : E → G} {v : E} (ha : DifferentiableAt ℝ a v)
    (hb : DifferentiableAt ℝ b v) :
    fderiv ℝ (fun z => WithLp.toLp 2 (a z,b z)) v =
      pairedL2Map (fderiv ℝ a v) (fderiv ℝ b v) := by
  have hp := ha.hasFDerivAt.prodMk hb.hasFDerivAt
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ F G).symm.hasFDerivAt.comp v hp).fderiv

theorem fderiv_branchMap (c : SmoothDecompositionChart d n r)
    (v : EuclideanSpace ℝ (Fin (expectedDimension d n r))) (hv : v ∈ c.chart.source) :
    fderiv ℝ (branchMap c) v = pairedL2Map
      (fderiv ℝ (fun y => (c.chart y).val) v)
      (fderiv ℝ (fun y => normalizedTuple (c.summands y)) v) := by
  have hi : ContDiffAt ℝ 1 (fun y => (c.chart y).val) v :=
    (c.input_smooth.of_le (by simp)).contDiffAt (c.chart.open_source.mem_nhds hv)
  have ho : ContDiffAt ℝ 1 (fun y => normalizedTuple (c.summands y)) v :=
    (c.output_smooth.of_le (by simp)).contDiffAt (c.chart.open_source.mem_nhds hv)
  have hinput := hi.differentiableAt one_ne_zero
  have houtput := ho.differentiableAt one_ne_zero
  exact pair_fderiv hinput houtput

theorem branch_jacobian_bound (c : SmoothDecompositionChart d n r)
    (v : EuclideanSpace ℝ (Fin (expectedDimension d n r))) (hv : v ∈ c.chart.source) :
    angularSlope r (c.chart v).val *
        ENNReal.ofReal ((fderiv ℝ (fun y => (c.chart y).val) v).toLinearMap.normDet) ≤
      ENNReal.ofReal ((fderiv ℝ (branchMap c) v).toLinearMap.normDet) := by
  rw [← smooth_chart_operatorNorm_eq_angularSlope c v hv,fderiv_branchMap c v hv]
  rw [← ENNReal.ofReal_mul (norm_nonneg (inducedDerivative
    (fderiv ℝ (fun y => (c.chart y).val) v)
    (fderiv ℝ (fun y => normalizedTuple (c.summands y)) v) (c.input_injective_derivative v hv)))]
  apply ENNReal.ofReal_le_ofReal
  exact opNorm_rangeInverseOperator_mul_normDet_le _ _ (c.input_injective_derivative v hv)

theorem graphChart_jacobian_bound
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (expectedDimension d n r)))
      (normalizedAnnularGraph d n r))
    (c : SmoothDecompositionChart d n r) (hsub : e.source ⊆ c.chart.source)
    (hformula : ∀ v ∈ e.source, (e v).val = branchMap c v)
    (v : EuclideanSpace ℝ (Fin (expectedDimension d n r))) (hv : v ∈ e.source) :
    angularSlope r (e v).val.ofLp.1 *
        ENNReal.ofReal ((fderiv ℝ (fun y => (e y).val.ofLp.1) v).toLinearMap.normDet) ≤
      ENNReal.ofReal ((fderiv ℝ (fun y => (e y).val) v).toLinearMap.normDet) := by
  have heq : (fun y => (e y).val) =ᶠ[𝓝 v] branchMap c := by
    filter_upwards [e.open_source.mem_nhds hv] with y hy using hformula y hy
  have hinputeq : (fun y => (e y).val.ofLp.1) =ᶠ[𝓝 v] fun y => (c.chart y).val := by
    filter_upwards [e.open_source.mem_nhds hv] with y hy
    rw [hformula y hy]
    rfl
  have hbase : (e v).val.ofLp.1 = (c.chart v).val := by rw [hformula v hv]; rfl
  rw [heq.fderiv_eq,hinputeq.fderiv_eq,hbase]
  exact branch_jacobian_bound c v (hsub hv)

/-- A global Borel weight equal to the actual slope on every smooth regular
input. No global measurability of the exceptional-point slope is asserted. -/
theorem exists_measurable_slopeWeight :
    ∃ w : Tensor ℝ d n → ℝ≥0∞, Measurable w ∧
      ∀ A ∈ smoothRegularSet d n r, w A = angularSlope r A := by
  have hEmb := MeasurableEmbedding.subtype_coe (measurableSet_regularSet d n r)
  obtain ⟨w,hw,hEq⟩ := hEmb.exists_measurable_extend
    (measurable_angularSlope_regularSet (d := d) (n := n) (r := r)) (fun _ => ⟨0⟩)
  refine ⟨w,hw,fun A hA => ?_⟩
  exact congrFun hEq ⟨A,smoothRegularSet_subset_regularSet hA⟩

end NLA.Proofs.TR06.NormalizedGraphArea

end
end

-- NLA.TR06.WeightedArea
section
/-
Copyright (c) 2022 Sébastien Gouëzel. All rights reserved.
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, George Stepaniants

Formalization affiliation: Department of Computing and Mathematical Sciences,
California Institute of Technology. Original TR-06 proof: Matthew J. Colbrook.
The pushforward argument follows Mathlib.MeasureTheory.Function.Jacobian,
with the previously proved rectangular immersion area formula.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal MeasureTheory
open MeasureTheory Set
namespace NLA.TR06.Area

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  {s : Set E} {f : E → F} {f' : E → E →L[ℝ] F}

local notation "ν" => (μHE[Module.finrank ℝ E] : Measure F)
local notation "μ" => (volume : Measure E)

/-- Push forward the exact rectangular Jacobian density. No measurability of
the chosen derivatives or finite-volume hypothesis is needed for this identity. -/
theorem immersion_map_withDensity (hs : MeasurableSet s) (hf : Measurable f)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hfi : ∀ x ∈ s, Function.Injective (f' x)) (hinj : Set.InjOn f s) :
    Measure.map f (((μ).restrict s).withDensity
      (fun x => ENNReal.ofReal (f' x).toLinearMap.normDet)) = (ν).restrict (f '' s) := by
  apply Measure.ext
  intro t ht
  rw [Measure.map_apply hf ht, withDensity_apply _ (hf ht),
    Measure.restrict_restrict (hf ht), Measure.restrict_apply ht]
  rw [← immersion_area ((hf ht).inter hs)
    (fun x hx => (hf' x hx.2).mono inter_subset_right)
    (fun x hx => hfi x hx.2) (hinj.mono inter_subset_right)]
  rw [Set.image_preimage_inter]

/-- Weighted area for a measurable weight and an a.e. measurable rectangular
Jacobian. Actual chart applications must establish these intermediate premises. -/
theorem immersion_lintegral (hs : MeasurableSet s) (hf : Measurable f)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hfi : ∀ x ∈ s, Function.Injective (f' x)) (hinj : Set.InjOn f s)
    (hj : AEMeasurable (fun x => ENNReal.ofReal (f' x).toLinearMap.normDet) ((μ).restrict s))
    (w : F → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ y in f '' s, w y ∂ν) =
      ∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet * w (f x) ∂μ := by
  rw [← immersion_map_withDensity hs hf hf' hfi hinj,
    lintegral_map hw hf]
  exact lintegral_withDensity_eq_lintegral_mul₀ hj (hw.comp hf).aemeasurable

end NLA.TR06.Area

end
end

-- NLA.Proofs.TR06.NormalizedGraphAreaWeighted
section

/-! The retained rectangular weighted area theorem on an actual open smooth
chart. Global measurability is supplied by a proved measurable extension. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.NormalizedGraphArea
open scoped ENNReal MeasureTheory Topology
open MeasureTheory Set Filter
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace F] [BorelSpace F]

theorem open_immersion_lintegral {U s : Set E} (hU : IsOpen U)
    (f : E → F) (hf : ContDiffOn ℝ 1 f U)
    (hs : MeasurableSet s) (hsub : s ⊆ U)
    (hinj : InjOn f U) (hfi : ∀ x ∈ U, Function.Injective (fderiv ℝ f x))
    (w : F → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ y in f '' s, w y ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ E))) =
      ∫⁻ x in s, ENNReal.ofReal ((fderiv ℝ f x).toLinearMap.normDet) * w (f x) := by
  have hEmb := MeasurableEmbedding.subtype_coe hU.measurableSet
  have hfm : Measurable (U.domRestrict f) := hf.continuousOn.domRestrict.measurable
  obtain ⟨g,hgm,hEq⟩ := hEmb.exists_measurable_extend hfm (fun _ => ⟨0⟩)
  have hgf (x : E) (hx : x ∈ U) : g x = f x := congrFun hEq ⟨x,hx⟩
  have hderiv : ∀ x ∈ s, HasFDerivWithinAt g (fderiv ℝ f x) s x := by
    intro x hx
    have hlocal : g =ᶠ[𝓝 x] f := by
      filter_upwards [hU.mem_nhds (hsub hx)] with y hy using hgf y hy
    have hb := ((hf.contDiffAt (hU.mem_nhds (hsub hx))).differentiableAt one_ne_zero).hasFDerivAt
    exact (hb.congr_of_eventuallyEq hlocal).hasFDerivWithinAt
  have hgi : InjOn g s := by
    intro x hx y hy hxy
    apply hinj (hsub hx) (hsub hy)
    rwa [hgf x (hsub hx),hgf y (hsub hy)] at hxy
  have hJac : ContinuousOn (fun x => ENNReal.ofReal ((fderiv ℝ f x).toLinearMap.normDet)) U :=
    ENNReal.continuous_ofReal.comp_continuousOn
      (NLA.TR06.Area.continuous_normDet.comp_continuousOn
        (hf.continuousOn_fderiv_of_isOpen hU le_rfl))
  have harea := NLA.TR06.Area.immersion_lintegral hs hgm hderiv
    (fun x hx => hfi x (hsub hx)) hgi ((hJac.mono hsub).aemeasurable hs) w hw
  rw [Set.image_congr (fun x hx => hgf x (hsub hx))] at harea
  rw [harea]
  apply setLIntegral_congr_fun hs
  intro x hx
  simp only [hgf x (hsub hx)]

end NLA.Proofs.TR06.NormalizedGraphArea

end
end

-- NLA.Proofs.TR06.NormalizedGraphAreaPiece
section

/-! Literal weighted input area is bounded by the area of one selected actual
graph branch, on every measurable subordinate input piece. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.NormalizedGraphArea
open scoped ENNReal MeasureTheory Topology
open MeasureTheory Set Filter NLA.TR06 NormalizedGraphCharts
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

def InputGraphChart.parameterPiece (C : InputGraphChart d n r) (P : Set (Tensor ℝ d n)) :
    Set (EuclideanSpace ℝ (Fin (expectedDimension d n r))) :=
  C.graph.source ∩ C.input ⁻¹' P

def InputGraphChart.graphPiece (C : InputGraphChart d n r) (P : Set (Tensor ℝ d n)) :
    Set (NormalizedGraphAmbient d n r) :=
  (fun v => (C.graph v).val) '' C.parameterPiece P

theorem InputGraphChart.parameterPiece_measurable (C : InputGraphChart d n r)
    (P : Set (Tensor ℝ d n)) (hP : MeasurableSet P) : MeasurableSet (C.parameterPiece P) := by
  have hm := hP.preimage C.input_continuousOn.domRestrict.measurable
  have heq : Subtype.val '' ((C.graph.source.domRestrict C.input) ⁻¹' P) = C.parameterPiece P := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,hPx⟩
      exact ⟨⟨x,hx⟩,hPx,rfl⟩
  rw [← heq]
  exact C.graph.open_source.measurableSet.subtype_image hm

theorem InputGraphChart.input_parameterPiece (C : InputGraphChart d n r)
    (P : Set (Tensor ℝ d n)) (hPsub : P ⊆ C.inputImage) :
    C.input '' C.parameterPiece P = P := by
  apply subset_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact hv.2
  · intro A hA
    obtain ⟨v,hv,hvA⟩ := hPsub hA
    exact ⟨v,⟨hv,by simpa only [mem_preimage, hvA] using hA⟩,hvA⟩

theorem InputGraphChart.graphPiece_subset (C : InputGraphChart d n r)
    (P : Set (Tensor ℝ d n)) : C.graphPiece P ⊆ normalizedAnnularGraph d n r := by
  rintro _ ⟨v,_hv,rfl⟩
  exact (C.graph v).property

theorem InputGraphChart.inputProjection_mem_piece (C : InputGraphChart d n r)
    (P : Set (Tensor ℝ d n)) (z : NormalizedGraphAmbient d n r) (hz : z ∈ C.graphPiece P) :
    inputProjection z ∈ P := by
  obtain ⟨v,hv,rfl⟩ := hz
  change inputProjection (C.graph v).val ∈ P
  rw [C.formula v hv.1]
  exact hv.2

theorem InputGraphChart.graphPiece_measurable (C : InputGraphChart d n r)
    (P : Set (Tensor ℝ d n)) (hP : MeasurableSet P) : MeasurableSet (C.graphPiece P) := by
  apply Area.image_measurable (C.parameterPiece_measurable P hP)
  · intro v hv
    have hb : ContDiffAt ℝ 1 (fun y => (C.graph y).val) v :=
      (C.smooth.of_le (by simp)).contDiffAt (C.graph.open_source.mem_nhds hv.1)
    exact (hb.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  · intro x hx y hy hxy
    exact C.graph.injOn hx.1 hy.1 (Subtype.ext hxy)

theorem InputGraphChart.jacobian_bound (C : InputGraphChart d n r)
    (v : EuclideanSpace ℝ (Fin (expectedDimension d n r))) (hv : v ∈ C.graph.source) :
    angularSlope r (C.input v) *
        ENNReal.ofReal ((fderiv ℝ C.input v).toLinearMap.normDet) ≤
      ENNReal.ofReal ((fderiv ℝ (fun y => (C.graph y).val) v).toLinearMap.normDet) := by
  have h := graphChart_jacobian_bound C.graph C.original C.source_subset C.formula v hv
  have heq : (fun y => (C.graph y).val.ofLp.1) =ᶠ[𝓝 v] C.input := by
    filter_upwards [C.graph.open_source.mem_nhds hv] with y hy
    rw [C.formula y hy]
    rfl
  have hbase : (C.graph v).val.ofLp.1 = C.input v := by rw [C.formula v hv]; rfl
  rwa [heq.fderiv_eq,hbase] at h

theorem InputGraphChart.piece_angularIntegral_le_graphVolume (C : InputGraphChart d n r)
    (P : Set (Tensor ℝ d n)) (hP : MeasurableSet P) (hPsub : P ⊆ C.inputImage) :
    (∫⁻ A in P, angularSlope r A
      ∂(Measure.euclideanHausdorffMeasure (expectedDimension d n r))) ≤
      (Measure.euclideanHausdorffMeasure (expectedDimension d n r)) (C.graphPiece P) := by
  let s := C.parameterPiece P
  have hs : MeasurableSet s := C.parameterPiece_measurable P hP
  have hssource : s ⊆ C.graph.source := inter_subset_left
  have hinputSmooth : ContDiffOn ℝ 1 C.input C.graph.source :=
    (C.original.input_smooth.of_le (by simp)).mono C.source_subset
  have hinputDeriv : ∀ v ∈ C.graph.source, Function.Injective (fderiv ℝ C.input v) :=
    fun v hv => C.original.input_injective_derivative v (C.source_subset hv)
  obtain ⟨w,hw,hweight⟩ := exists_measurable_slopeWeight (d := d) (n := n) (r := r)
  have hwP (A : Tensor ℝ d n) (hA : A ∈ P) : w A = angularSlope r A := by
    obtain ⟨v,hv,rfl⟩ := hPsub hA
    exact hweight _ ⟨C.original,v,C.source_subset hv,rfl⟩
  have hwv (v : EuclideanSpace ℝ (Fin (expectedDimension d n r)))
      (hv : v ∈ C.graph.source) : w (C.input v) = angularSlope r (C.input v) :=
    hweight _ ⟨C.original,v,C.source_subset hv,rfl⟩
  have hweighted := open_immersion_lintegral C.graph.open_source C.input hinputSmooth hs
    hssource C.input_injOn hinputDeriv w hw
  simp only [finrank_euclideanSpace_fin] at hweighted
  rw [C.input_parameterPiece P hPsub] at hweighted
  have hgraphArea : (Measure.euclideanHausdorffMeasure (expectedDimension d n r)) (C.graphPiece P) =
      ∫⁻ v in s, ENNReal.ofReal ((fderiv ℝ (fun y => (C.graph y).val) v).toLinearMap.normDet) := by
    have hf : ∀ v ∈ s, HasFDerivWithinAt (fun y => (C.graph y).val)
        (fderiv ℝ (fun y => (C.graph y).val) v) s v := by
      intro v hv
      have hb : ContDiffAt ℝ 1 (fun y => (C.graph y).val) v :=
        (C.smooth.of_le (by simp)).contDiffAt (C.graph.open_source.mem_nhds hv.1)
      exact (hb.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    have hi : ∀ v ∈ s, Function.Injective (fderiv ℝ (fun y => (C.graph y).val) v) :=
      fun v hv => C.derivative_injective v hv.1
    have hinj : InjOn (fun y => (C.graph y).val) s := by
      intro x hx y hy hxy
      exact C.graph.injOn hx.1 hy.1 (Subtype.ext hxy)
    simpa only [finrank_euclideanSpace_fin, InputGraphChart.graphPiece, s] using
      (Area.immersion_area hs hf hi hinj)
  calc
    _ = ∫⁻ A in P, w A ∂(Measure.euclideanHausdorffMeasure (expectedDimension d n r)) :=
      setLIntegral_congr_fun hP (fun A hA => (hwP A hA).symm)
    _ = ∫⁻ v in s, ENNReal.ofReal ((fderiv ℝ C.input v).toLinearMap.normDet) * w (C.input v) := hweighted
    _ ≤ ∫⁻ v in s, ENNReal.ofReal ((fderiv ℝ (fun y => (C.graph y).val) v).toLinearMap.normDet) := by
      apply setLIntegral_mono' hs
      intro v hv
      rw [hwv v hv.1,mul_comm]
      exact C.jacobian_bound v hv.1
    _ = _ := hgraphArea.symm

end NLA.Proofs.TR06.NormalizedGraphArea

end
end

-- NLA.Proofs.TR06.NormalizedGraphArea
section

/-! Actual annular angular integrability follows from finite volume of the
literal normalized decomposition graph. No annular integrability assumption is
used: a countable input partition selects disjoint actual graph branches. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.NormalizedGraphArea
open scoped ENNReal MeasureTheory
open MeasureTheory Set Function NLA.TR06 NormalizedGraphCharts
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

theorem annular_angularIntegral_le_graphVolume (hd : 0 < d) :
    (∫⁻ A in HomogeneousGaussian.annulus (smoothRegularSet d n r), angularSlope r A
      ∂(Measure.euclideanHausdorffMeasure (expectedDimension d n r))) ≤
      (Measure.euclideanHausdorffMeasure (expectedDimension d n r))
        (normalizedAnnularGraph d n r) := by
  classical
  by_cases hne : (HomogeneousGaussian.annulus (smoothRegularSet d n r)).Nonempty
  · obtain ⟨C,P,hPmeas,hPdisj,hcover,hPsub⟩ := exists_countable_input_partition hd hne
    let Q : ℕ → Set (NormalizedGraphAmbient d n r) := fun j => (C j).graphPiece (P j)
    have hQmeas : ∀ j, MeasurableSet (Q j) := fun j =>
      (C j).graphPiece_measurable (P j) (hPmeas j)
    have hQdisj : Pairwise (Disjoint on Q) := by
      intro i j hij
      apply disjoint_left.mpr
      intro z hi hj
      exact disjoint_left.mp (hPdisj hij)
        ((C i).inputProjection_mem_piece (P i) z hi)
        ((C j).inputProjection_mem_piece (P j) z hj)
    have hQsub : (⋃ j, Q j) ⊆ normalizedAnnularGraph d n r := by
      intro z hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      exact (C j).graphPiece_subset (P j) hj
    calc
      _ = ∑' j, ∫⁻ A in P j, angularSlope r A
          ∂(Measure.euclideanHausdorffMeasure (expectedDimension d n r)) := by
        rw [hcover,lintegral_iUnion hPmeas hPdisj]
      _ ≤ ∑' j, (Measure.euclideanHausdorffMeasure (expectedDimension d n r)) (Q j) :=
        ENNReal.tsum_le_tsum (fun j =>
          (C j).piece_angularIntegral_le_graphVolume (P j) (hPmeas j) (hPsub j))
      _ = (Measure.euclideanHausdorffMeasure (expectedDimension d n r)) (⋃ j, Q j) :=
        (measure_iUnion hQdisj hQmeas).symm
      _ ≤ _ := measure_mono hQsub
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp

theorem actualAnnularBounds_of_graphVolume_lt_top (hd : 0 < d)
    (hfinite : (Measure.euclideanHausdorffMeasure (expectedDimension d n r))
      (normalizedAnnularGraph d n r) < ⊤) :
    (Measure.euclideanHausdorffMeasure (expectedDimension d n r))
        (HomogeneousGaussian.annulus (smoothRegularSet d n r)) < ⊤ ∧
      (∫⁻ A in HomogeneousGaussian.annulus (smoothRegularSet d n r), angularSlope r A
        ∂(Measure.euclideanHausdorffMeasure (expectedDimension d n r))) < ⊤ :=
  ⟨annular_volume_lt_top_of_graph_volume_lt_top hfinite,
    (annular_angularIntegral_le_graphVolume hd).trans_lt hfinite⟩

end NLA.Proofs.TR06.NormalizedGraphArea

end
end

-- NLA.TR06.PolynomialNull
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants

Department of Computing and Mathematical Sciences, California Institute of
Technology. Original mathematical proof of TR-06: Matthew J. Colbrook.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace NLA.TR06

/-- Complex polynomial evaluation along real coordinates is continuous. -/
theorem continuous_real_polynomial_eval {m : ℕ} (p : MvPolynomial (Fin m) ℂ) :
    Continuous (fun x : Fin m → ℝ => MvPolynomial.eval (fun i => (x i : ℂ)) p) :=
  (MvPolynomial.continuous_eval p).comp
    (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))

/-- Splitting off coordinate zero preserves ordinary product Lebesgue measure. -/
theorem measurePreserving_fin_cons (m : ℕ) :
    MeasurePreserving (fun z : (Fin m → ℝ) × ℝ => (Fin.cons z.2 z.1 : Fin (m + 1) → ℝ)) volume volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
  have hs : MeasurePreserving (Prod.swap : (Fin m → ℝ) × ℝ → ℝ × (Fin m → ℝ))
      volume volume := Measure.measurePreserving_swap
  have hf : (fun z : (Fin m → ℝ) × ℝ => (Fin.cons z.2 z.1 : Fin (m + 1) → ℝ)) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm ∘ Prod.swap := by
    funext z
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  rw [hf]
  exact h.comp hs

/-- A nonzero complex polynomial vanishes on a Lebesgue-null subset of real
coordinate space. No generic-rank or semialgebraic-volume conclusion is assumed. -/
theorem real_polynomial_zero_locus_null (m : ℕ) (p : MvPolynomial (Fin m) ℂ)
    (hp : p ≠ 0) :
    (volume : Measure (Fin m → ℝ))
      {x | MvPolynomial.eval (fun i => (x i : ℂ)) p = 0} = 0 := by
  classical
  induction m with
  | zero =>
    have hc : p.coeff 0 ≠ 0 := by
      intro h
      apply hp
      rw [MvPolynomial.eq_C_of_isEmpty p, h, map_zero]
    have hempty : {x : Fin 0 → ℝ | MvPolynomial.eval (fun i => (x i : ℂ)) p = 0} = ∅ := by
      ext x
      rw [MvPolynomial.eq_C_of_isEmpty p]
      simp only [MvPolynomial.eval_C, hc, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    rw [hempty, measure_empty]
  | succ m ih =>
    let P := MvPolynomial.finSuccEquiv ℂ m p
    have hP : P ≠ 0 := by
      intro h
      exact hp ((MvPolynomial.finSuccEquiv ℂ m).injective (h.trans (map_zero _).symm))
    obtain ⟨j, hj⟩ : ∃ j : ℕ, P.coeff j ≠ 0 := by
      by_contra! h
      apply hP
      apply Polynomial.ext
      intro j
      simpa only [Polynomial.coeff_zero] using h j
    have hcoeff : ∀ᵐ x : Fin m → ℝ ∂volume,
        MvPolynomial.eval (fun i => (x i : ℂ)) (P.coeff j) ≠ 0 := by
      rw [ae_iff]
      simpa using ih (P.coeff j) hj
    let S : Set (Fin (m + 1) → ℝ) :=
      {x | MvPolynomial.eval (fun i => (x i : ℂ)) p = 0}
    have hS : MeasurableSet S :=
      (isClosed_eq (continuous_real_polynomial_eval p) continuous_const).measurableSet
    have hcons := measurePreserving_fin_cons m
    rw [← hcons.measure_preimage hS.nullMeasurableSet]
    apply Measure.measure_prod_null_of_ae_null (hS.preimage hcons.measurable)
    filter_upwards [hcoeff] with x hx
    let Q : Polynomial ℂ := Polynomial.map (MvPolynomial.eval (fun i => (x i : ℂ))) P
    have hQ : Q ≠ 0 := by
      intro h
      have hc := congrArg (fun q : Polynomial ℂ => q.coeff j) h
      simp only [Q, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      exact hx hc
    have hfinite : {t : ℝ | Polynomial.eval (t : ℂ) Q = 0}.Finite := by
      exact Set.Finite.preimage Complex.ofReal_injective.injOn
        (Polynomial.finite_setOfPred_isRoot hQ)
    have hnull := hfinite.countable.measure_zero (volume : Measure ℝ)
    change volume {t : ℝ | MvPolynomial.eval
      (fun i => (((Fin.cons t x : Fin (m + 1) → ℝ) i) : ℂ)) p = 0} = 0
    have hset : {t : ℝ | MvPolynomial.eval
        (fun i => (((Fin.cons t x : Fin (m + 1) → ℝ) i) : ℂ)) p = 0} =
        {t : ℝ | Polynomial.eval (t : ℂ) Q = 0} := by
      ext t
      have heval : (fun i => (((Fin.cons t x : Fin (m + 1) → ℝ) i) : ℂ)) =
          (Fin.cons (t : ℂ) (fun i => (x i : ℂ)) : Fin (m + 1) → ℂ) := by
        funext i
        refine Fin.cases ?_ (fun k => ?_) i <;> simp
      simp only [Set.mem_ofPred_eq, heval, MvPolynomial.eval_eq_eval_mv_eval', Q, P]
    rw [hset]
    exact hnull

end NLA.TR06

end
end

-- NLA.TR06.NullImage
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants

Department of Computing and Mathematical Sciences, California Institute of
Technology. Original TR-06 mathematical proof: Matthew J. Colbrook.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal
open MeasureTheory Set
namespace NLA.TR06

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace F] [BorelSpace F]

-- Keep the independently reviewed finite-dimensional target interface.
-- The proof only uses its metric and Borel structures.
set_option linter.unusedSectionVars false in
/-- A C1 map sends an arbitrary Lebesgue-null source set to a set null for
normalized Hausdorff measure in the SOURCE dimension. No injectivity,
source measurability, or tensor-specific regularity premise is assumed. -/
theorem contDiff_image_null (f : E → F) (s : Set E)
    (hf : ContDiff ℝ 1 f) (hs : (volume : Measure E) s = 0) :
    (μHE[Module.finrank ℝ E] : Measure F) (f '' s) = 0 := by
  have hball (j : ℕ) :
      (μHE[Module.finrank ℝ E] : Measure F)
        (f '' (s ∩ Metric.closedBall 0 (j : ℝ))) = 0 := by
    obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
      (convex_closedBall (0 : E) (j : ℝ)) (isCompact_closedBall (0 : E) (j : ℝ))
    have hsource : (μHE[Module.finrank ℝ E] : Measure E)
        (s ∩ Metric.closedBall 0 (j : ℝ)) = 0 := by
      rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
      exact measure_mono_null inter_subset_left hs
    apply le_antisymm ?_ bot_le
    calc
      _ ≤ (K : ℝ≥0∞) ^ Module.finrank ℝ E *
          (μHE[Module.finrank ℝ E] : Measure E)
            (s ∩ Metric.closedBall 0 (j : ℝ)) :=
        Area.euclidean_image_le_of_lipschitzOn (hK.mono inter_subset_right) _
      _ = 0 := by rw [hsource, mul_zero]
  have hexhaust : f '' s = ⋃ j : ℕ, f '' (s ∩ Metric.closedBall 0 (j : ℝ)) := by
    rw [← Set.image_iUnion, Metric.iUnion_inter_closedBall_nat s (0 : E)]
  rw [hexhaust]
  exact measure_iUnion_null hball

end NLA.TR06

end
end

-- NLA.Proofs.TR06.AlgebraicLocusPolynomial
section

/-! Polynomial exceptional loci in the exact-dimensional real Euclidean
Segre parameters. No nullity in the ambient tensor dimension is used. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.AlgebraicLocus
open scoped BigOperators ENNReal MeasureTheory
open MeasureTheory

theorem real_polynomial_zero_null_fintype {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℂ) (hp : p ≠ 0) :
    (volume : Measure (σ → ℝ)) {x | MvPolynomial.eval (fun i => (x i : ℂ)) p = 0} = 0 := by
  classical
  let e := Fintype.equivFin σ
  let p' := MvPolynomial.rename e p
  have hp' : p' ≠ 0 := by
    intro hzero
    apply hp
    apply MvPolynomial.rename_injective e e.injective
    exact hzero.trans (map_zero _).symm
  have hzero := NLA.TR06.real_polynomial_zero_locus_null (Fintype.card σ) p' hp'
  have hclosed : MeasurableSet {x : Fin (Fintype.card σ) → ℝ |
      MvPolynomial.eval (fun i => (x i : ℂ)) p' = 0} :=
    (isClosed_eq (NLA.TR06.continuous_real_polynomial_eval p') continuous_const).measurableSet
  have hpres := volume_measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card σ) => ℝ) e
  have hset : (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card σ) => ℝ) e) ⁻¹'
      {x | MvPolynomial.eval (fun i => (x i : ℂ)) p' = 0} =
      {x : σ → ℝ | MvPolynomial.eval (fun i => (x i : ℂ)) p = 0} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,p',MvPolynomial.eval_rename,
      Function.comp_def,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
  rw [← hset,hpres.measure_preimage hclosed.nullMeasurableSet]
  exact hzero

theorem real_polynomial_zero_null_euclidean {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℂ) (hp : p ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ σ))
      {z | MvPolynomial.eval (fun i => (z i : ℂ)) p = 0} = 0 := by
  have hcont : Continuous (fun x : σ → ℝ => MvPolynomial.eval (fun i => (x i : ℂ)) p) :=
    (MvPolynomial.continuous_eval p).comp
      (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))
  have hclosed : MeasurableSet {x : σ → ℝ |
      MvPolynomial.eval (fun i => (x i : ℂ)) p = 0} :=
    (isClosed_eq hcont continuous_const).measurableSet
  have h := (PiLp.volume_preserving_ofLp σ).measure_preimage hclosed.nullMeasurableSet
  rw [real_polynomial_zero_null_fintype p hp] at h
  exact h

theorem contDiff_real_polynomial {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun z : EuclideanSpace ℝ σ => MvPolynomial.eval (fun i => z i) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using
      (contDiff_const : ContDiff ℝ k (fun _ : EuclideanSpace ℝ σ => c))
  | add p q hp hq => simpa only [MvPolynomial.eval_add] using hp.add hq
  | mul_X p c hp =>
    simpa only [MvPolynomial.eval_mul,MvPolynomial.eval_X] using
      hp.mul (contDiff_piLp_apply (p := 2) (i := c))

theorem contDiff_segreSum {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (q₀ : Fin r → NLA.TR06.TensorIndex d n) (k : WithTop ℕ∞) :
    ContDiff ℝ k (NLA.TR06.Segre.sum (𝕜 := ℝ) q₀) := by
  apply (contDiff_piLp 2).mpr
  intro q
  simpa only [NLA.TR06.Segre.eval_sumPolynomial] using
    contDiff_real_polynomial (NLA.TR06.Segre.sumPolynomial ℝ q₀ q) k

end NLA.Proofs.TR06.AlgebraicLocus

end
end

-- NLA.Proofs.TR06.AlgebraicLocusPullback
section

/-! A nonzero pullback to the genuine integral Segre source is nonzero in
every exact-dimensional pivot pattern. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.AlgebraicLocus
open scoped BigOperators
open NLA.TR06 NLA.TR06.Proposed
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

def rawAnchorPolynomial (q₀ : Fin r → TensorIndex d n) :
    MvPolynomial (OrderedFactorIndex d n r) ℂ :=
  ∏ i : Fin r, ∏ j : Fin d, MvPolynomial.X (i,⟨j,q₀ i j⟩)

theorem rawAnchorPolynomial_ne_zero (q₀ : Fin r → TensorIndex d n) :
    rawAnchorPolynomial q₀ ≠ 0 := by
  classical
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => MvPolynomial.X_ne_zero _

theorem exists_decomposition_eval_ne_zero_of_source_pullback
    (q₀ : Fin r → TensorIndex d n) (p : MvPolynomial (TensorIndex d n) ℂ)
    (hp : additionAlgebraHom d n r p ≠ 0) :
    ∃ (A : Tensor ℂ d n) (a : Fin r → Tensor ℂ d n),
      Decomposes a A ∧ MvPolynomial.eval (fun q => A q) p ≠ 0 := by
  classical
  have hraw : (additionAlgebraHom d n r p).val ≠ 0 := by
    intro h
    apply hp
    exact Subtype.ext h
  obtain ⟨x,hx⟩ := Segre.exists_eval_ne_zero
    ((additionAlgebraHom d n r p).val * rawAnchorPolynomial q₀)
    (mul_ne_zero hraw (rawAnchorPolynomial_ne_zero q₀))
  rw [map_mul] at hx
  have hxraw := (mul_ne_zero_iff.mp hx).1
  have hxanchor := (mul_ne_zero_iff.mp hx).2
  let u : Fin r → (j : Fin d) → Fin (n j) → ℂ := fun i j k => x (i,⟨j,k⟩)
  let a : Fin r → Tensor ℂ d n := fun i => pureTensor (u i)
  have hpivot (i : Fin r) : a i (q₀ i) ≠ 0 := by
    have hprod : (∏ i : Fin r, ∏ j : Fin d, x (i,⟨j,q₀ i j⟩)) ≠ 0 := by
      simpa only [rawAnchorPolynomial,map_prod,MvPolynomial.eval_X] using hxanchor
    exact Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
  have ha (i : Fin r) : RankOne (a i) := by
    refine ⟨?_,u i,rfl⟩
    intro hzero
    apply hpivot i
    have h := congrArg (fun A : Tensor ℂ d n => A (q₀ i)) hzero
    simpa only [PiLp.zero_apply] using h
  have heval : MvPolynomial.eval x (additionAlgebraHom d n r p).val =
      MvPolynomial.eval (fun q => (∑ i, a i) q) p := by
    have h := AlgHom.congr_fun (character_comp_addition (factorCharacter u)) p
    rw [characterTuple_factorCharacter] at h
    have hxeta : (fun y : OrderedFactorIndex d n r => u y.1 y.2.1 y.2.2) = x := by
      funext y
      rcases y with ⟨i,⟨j,k⟩⟩
      rfl
    simpa only [factorCharacter,AlgHom.comp_apply,MvPolynomial.aeval_eq_eval,
      Subalgebra.val_apply,hxeta,a] using h
  exact ⟨∑ i, a i,a,⟨ha,rfl⟩,heval ▸ hxraw⟩

theorem pivot_pullback_ne_zero_of_source_pullback
    (q₀ : Fin r → TensorIndex d n) (p : MvPolynomial (TensorIndex d n) ℂ)
    (hp : additionAlgebraHom d n r p ≠ 0) : Segre.pullback q₀ p ≠ 0 := by
  obtain ⟨A,a,ha,hpA⟩ := exists_decomposition_eval_ne_zero_of_source_pullback q₀ p hp
  exact Segre.pullback_ne_zero_of_decomposition q₀ p A a ha hpA

end NLA.Proofs.TR06.AlgebraicLocus

end
end

-- NLA.Proofs.TR06.AlgebraicLocusNull
section

/-! Actual expected-dimensional Hausdorff nullity of bad sampling tensors,
using every finite Segre pivot pattern and source-dimensional null images. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.AlgebraicLocus
open scoped BigOperators ENNReal MeasureTheory
open MeasureTheory Set NLA.TR06 NLA.TR06.Proposed
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

theorem eval_real_pivot_pullback (q₀ : Fin r → TensorIndex d n)
    (p : MvPolynomial (TensorIndex d n) ℂ) (z : Segre.Parameter ℝ q₀) :
    MvPolynomial.eval (fun c => (z c : ℂ)) (Segre.pullback q₀ p) =
      MvPolynomial.eval (fun q => complexify (Segre.sum q₀ z) q) p := by
  have h := Segre.eval_pullback q₀ (Segre.complexParameter q₀ z) p
  rw [Segre.sum_complexParameter] at h
  exact h

theorem pivot_bad_image_null (q₀ : Fin r → TensorIndex d n)
    (p : MvPolynomial (TensorIndex d n) ℂ) (hp : Segre.pullback q₀ p ≠ 0) :
    (Measure.euclideanHausdorffMeasure (expectedDimension d n r) : Measure (Tensor ℝ d n))
      (Segre.sum q₀ '' {z : Segre.Parameter ℝ q₀ |
        MvPolynomial.eval (fun q => complexify (Segre.sum q₀ z) q) p = 0}) = 0 := by
  have hsource : (volume : Measure (Segre.Parameter ℝ q₀))
      {z | MvPolynomial.eval (fun q => complexify (Segre.sum q₀ z) q) p = 0} = 0 := by
    simpa only [eval_real_pivot_pullback] using
      real_polynomial_zero_null_euclidean (Segre.pullback q₀ p) hp
  have h := contDiff_image_null (Segre.sum q₀) _ (contDiff_segreSum q₀ 1) hsource
  rwa [(Segre.dimension_statement d n r q₀).2.1] at h

theorem decomposable_bad_hausdorff_null
    (p : MvPolynomial (TensorIndex d n) ℂ) (hp : additionAlgebraHom d n r p ≠ 0) :
    (Measure.euclideanHausdorffMeasure (expectedDimension d n r) : Measure (Tensor ℝ d n))
      {A | (∃ a : Fin r → Tensor ℝ d n, Decomposes a A) ∧
        MvPolynomial.eval (fun q => complexify A q) p = 0} = 0 := by
  classical
  have hcover : {A : Tensor ℝ d n | (∃ a : Fin r → Tensor ℝ d n, Decomposes a A) ∧
        MvPolynomial.eval (fun q => complexify A q) p = 0} ⊆
      ⋃ q₀ : Fin r → TensorIndex d n, Segre.sum q₀ ''
        {z : Segre.Parameter ℝ q₀ |
          MvPolynomial.eval (fun q => complexify (Segre.sum q₀ z) q) p = 0} := by
    rintro A ⟨⟨a,ha⟩,hbad⟩
    have hpivot (i : Fin r) : ∃ q : TensorIndex d n, a i q ≠ 0 := by
      by_contra! h
      apply (ha.1 i).1
      ext q
      exact h q
    choose q₀ hq₀ using hpivot
    obtain ⟨z,_hz,hz⟩ := Segre.represented_of_nonzero_pivots q₀ a ha.1 hq₀
    have hsum : Segre.sum q₀ z = A := by
      change (∑ i, Segre.summands q₀ z i) = A
      rw [hz]
      exact ha.2
    apply mem_iUnion.mpr
    refine ⟨q₀,z,?_,hsum⟩
    change MvPolynomial.eval (fun q => complexify (Segre.sum q₀ z) q) p = 0
    rwa [hsum]
  apply measure_mono_null hcover
  apply measure_iUnion_null
  intro q₀
  exact pivot_bad_image_null q₀ p (pivot_pullback_ne_zero_of_source_pullback q₀ p hp)

theorem measurableSet_real_polynomial_zero (p : MvPolynomial (TensorIndex d n) ℂ) :
    MeasurableSet {A : Tensor ℝ d n | MvPolynomial.eval (fun q => complexify A q) p = 0} := by
  have hcont : Continuous (fun A : Tensor ℝ d n =>
      MvPolynomial.eval (fun q => complexify A q) p) :=
    (MvPolynomial.continuous_eval p).comp
      (continuous_pi fun q => Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ q))
  exact (isClosed_eq hcont continuous_const).measurableSet

theorem sampling_bad_polynomial_null
    (p : MvPolynomial (TensorIndex d n) ℂ) (hp : additionAlgebraHom d n r p ≠ 0) :
    tensorVolume d n r {A | MvPolynomial.eval (fun q => complexify A q) p = 0} = 0 := by
  rw [tensorVolume,Measure.restrict_apply (measurableSet_real_polynomial_zero p)]
  have hsubset : {A : Tensor ℝ d n | MvPolynomial.eval (fun q => complexify A q) p = 0} ∩
      identifiableRealSet d n r ⊆
      {A | (∃ a : Fin r → Tensor ℝ d n, Decomposes a A) ∧
        MvPolynomial.eval (fun q => complexify A q) p = 0} :=
    fun A hA => ⟨hA.2.1.1,hA.1⟩
  exact measure_mono_null hsubset (decomposable_bad_hausdorff_null p hp)

theorem sampling_ae_polynomial_ne_zero
    (p : MvPolynomial (TensorIndex d n) ℂ) (hp : additionAlgebraHom d n r p ≠ 0) :
    ∀ᵐ A ∂tensorVolume d n r, MvPolynomial.eval (fun q => complexify A q) p ≠ 0 := by
  rw [ae_iff]
  simpa only [not_ne_iff] using sampling_bad_polynomial_null p hp

theorem exists_real_decomposition_good (hd : 0 < d)
    (q₀ : Fin r → TensorIndex d n) (p : MvPolynomial (TensorIndex d n) ℂ)
    (hp : additionAlgebraHom d n r p ≠ 0) :
    ∃ (A : Tensor ℝ d n) (a : Fin r → Tensor ℝ d n),
      Decomposes a A ∧ MvPolynomial.eval (fun q => complexify A q) p ≠ 0 := by
  obtain ⟨A,a,ha,hpA⟩ := exists_decomposition_eval_ne_zero_of_source_pullback q₀ p hp
  obtain ⟨z,_hz,hdec,hgood⟩ := Segre.real_witness_statement d n r hd q₀ p A a ha hpA
  exact ⟨Segre.sum q₀ z,Segre.summands q₀ z,hdec,hgood⟩

end NLA.Proofs.TR06.AlgebraicLocus

end
end

