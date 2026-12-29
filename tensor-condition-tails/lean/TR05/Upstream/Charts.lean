import TR05.Upstream.Differential
/- Adaptation of OpenProblemsInNLA TR-06. Original notices below.
See lean/NOTICE.md for source and modifications. -/
set_option linter.all false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 2048

-- NLA.TR06.MetricSlope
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
open scoped BigOperators ENNReal MeasureTheory Topology
open MeasureTheory Set Filter

namespace NLA.TR06

variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- Reordering summands acts isometrically on the product Frobenius space. -/
def permuteAngular (σ : Equiv.Perm (Fin r)) :
    AngularOutput d n r ≃ₗᵢ[ℝ] AngularOutput d n r :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.prodCongr σ.symm (Equiv.refl (TensorIndex d n)))

@[simp] theorem permuteAngular_apply (σ : Equiv.Perm (Fin r))
    (x : AngularOutput d n r) (q : Fin r × TensorIndex d n) :
    permuteAngular σ x q = x (σ q.1, q.2) := rfl

@[simp] theorem normalizedTuple_perm (a : Fin r → Tensor ℝ d n)
    (σ : Equiv.Perm (Fin r)) :
    normalizedTuple (a ∘ σ) = permuteAngular σ (normalizedTuple a) := by
  ext q
  rfl

theorem decomposes_perm {a : Fin r → Tensor ℝ d n} {A : Tensor ℝ d n}
    (ha : Decomposes a A) (σ : Equiv.Perm (Fin r)) : Decomposes (a ∘ σ) A := by
  refine ⟨fun i => ha.1 (σ i), ?_⟩
  simpa only [Function.comp_apply, Equiv.sum_comp] using ha.2

theorem edist_normalizedTuple_perm (a b : Fin r → Tensor ℝ d n)
    (σ : Equiv.Perm (Fin r)) :
    edist (normalizedTuple (a ∘ σ)) (normalizedTuple (b ∘ σ)) =
      edist (normalizedTuple a) (normalizedTuple b) := by
  simp only [normalizedTuple_perm, (permuteAngular σ).isometry.edist_eq]

/-- Identifiability reduces the choice-free infimum to a finite permutation
orbit, with either chosen ordering of the two inputs. -/
theorem angularDistance_eq_iInf_perm {A B : Tensor ℝ d n}
    {a b : Fin r → Tensor ℝ d n}
    (hA : Identifiable r A) (hB : Identifiable r B)
    (ha : Decomposes a A) (hb : Decomposes b B) :
    angularDistance r A B =
      ⨅ σ : Equiv.Perm (Fin r), edist (normalizedTuple a) (normalizedTuple (b ∘ σ)) := by
  apply le_antisymm
  · refine le_iInf fun σ => ?_
    exact iInf_le_of_le a (iInf_le_of_le ha
      (iInf_le_of_le (b ∘ σ) (iInf_le_of_le (decomposes_perm hb σ) le_rfl)))
  · unfold angularDistance
    refine le_iInf fun a' => le_iInf fun ha' => le_iInf fun b' => le_iInf fun hb' => ?_
    obtain ⟨σ, hσ⟩ := hA a a' ha ha'
    obtain ⟨τ, hτ⟩ := hB b b' hb hb'
    have ha'eq : a' = a ∘ σ := funext hσ
    have hb'eq : b' = b ∘ τ := funext hτ
    have hreduce :
        edist (normalizedTuple a') (normalizedTuple b') =
          edist (normalizedTuple a) (normalizedTuple (b ∘ (σ.symm.trans τ))) := by
      rw [← edist_normalizedTuple_perm a' b' σ.symm, ha'eq, hb'eq]
      congr 2
      ext i q
      simp
    rw [hreduce]
    exact iInf_le _ (σ.symm.trans τ)

/-- A finite isometry orbit has no local effect on distance from the base
point: stabilizers give exact equality, and the other orbit points stay apart. -/
theorem eventually_iInf_isometry_edist_eq {ι X Y : Type*} [Finite ι]
    [MetricSpace X] [TopologicalSpace Y] {u : Y} {f : Y → X}
    (e : ι → X ≃ᵢ X) (hid : ∃ i, ∀ x, e i x = x)
    (hf : ContinuousAt f u) :
    ∀ᶠ v in 𝓝 u, (⨅ i, edist (f u) (e i (f v))) = edist (f u) (f v) := by
  have hi : ∀ i, ∀ᶠ v in 𝓝 u, edist (f u) (f v) ≤ edist (f u) (e i (f v)) := by
    intro i
    by_cases hfix : e i (f u) = f u
    · filter_upwards [] with v
      simpa only [hfix] using (((e i).isometry.edist_eq (f u) (f v)).symm.le)
    · have hleft : ContinuousAt (fun v => edist (f u) (f v)) u :=
        continuousAt_const.edist hf
      have hright : ContinuousAt (fun v => edist (f u) (e i (f v))) u :=
        continuousAt_const.edist ((e i).continuous.continuousAt.comp hf)
      exact (hleft.eventually_lt hright (by simpa using edist_pos.mpr (Ne.symm hfix))).mono
        (fun _ h => h.le)
  filter_upwards [Filter.eventually_all.mpr hi] with v hv
  apply le_antisymm
  · obtain ⟨i, hi⟩ := hid
    exact (iInf_le _ i).trans_eq (by rw [hi])
  · exact le_iInf hv

/-- On a sufficiently small chart neighborhood, the unordered normalized
distance is exactly the distance in the given smooth normalized branch. -/
theorem eventually_angularDistance_eq_chart_edist
    (c : DecompositionChart d n r)
    (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))) (hu : u ∈ c.chart.source) :
    ∀ᶠ v in 𝓝 u,
      angularDistance r (c.chart u).val (c.chart v).val =
        edist (normalizedTuple (c.summands u)) (normalizedTuple (c.summands v)) := by
  have hsource : c.chart.source ∈ 𝓝 u := c.chart.open_source.mem_nhds hu
  have hcont : ContinuousAt (fun v => normalizedTuple (c.summands v)) u :=
    c.output_smooth.continuousOn.continuousAt hsource
  have horbit := eventually_iInf_isometry_edist_eq
    (fun σ : Equiv.Perm (Fin r) => (permuteAngular (d := d) (n := n) σ).toIsometryEquiv)
    (by refine ⟨Equiv.refl _, ?_⟩; intro x; ext q; rfl) hcont
  filter_upwards [hsource, horbit] with v hv hdist
  rw [angularDistance_eq_iInf_perm (c.chart u).property.2 (c.chart v).property.2
    (c.decomposes u hu) (c.decomposes v hv)]
  simpa only [normalizedTuple_perm, LinearIsometryEquiv.coe_toIsometryEquiv] using hdist

section DifferentialRatio

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {g : E → G} {u : E} {f' : E →L[ℝ] F} {g' : E →L[ℝ] G}

/-- First-order bounds pass from two derivatives to the corresponding local
increments when the input derivative is injective. -/
theorem eventually_norm_sub_le_mul_norm_sub
    (hf : HasFDerivAt f f' u) (hg : HasFDerivAt g g' u)
    (hinj : Function.Injective f') {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ v, ‖g' v‖ ≤ C * ‖f' v‖) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 u, ‖g v - g u‖ ≤ (C + ε) * ‖f v - f u‖ := by
  obtain ⟨K, _, hK⟩ := f'.toLinearMap.injective_iff_antilipschitz.mp hinj
  have hcoord : (fun v => v - u) =O[𝓝 u] (fun v => f v - f u) :=
    (hf.isTheta_sub (hK.isInducing f'.continuous)).symm.isBigO
  have hδ : 0 < ε / (C + 1) := div_pos hε (by linarith)
  have hferr := (hf.isLittleO.trans_isBigO hcoord).bound hδ
  have hgerr := (hg.isLittleO.trans_isBigO hcoord).bound hδ
  filter_upwards [hferr, hgerr] with v hvf hvg
  have h1 : ‖f' (v - u)‖ ≤ ‖f v - f u‖ + ‖f v - f u - f' (v - u)‖ :=
    norm_le_insert _ _
  have h2 : ‖g v - g u‖ ≤ ‖g' (v - u)‖ + ‖g v - g u - g' (v - u)‖ := by
    simpa only [norm_sub_rev] using (norm_le_insert (g' (v - u)) (g v - g u))
  have h3 := hbound (v - u)
  have h4 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl hvf)) hC
  have hscale : (C + 1) * (ε / (C + 1)) = ε := by
    field_simp
  calc
    ‖g v - g u‖ ≤ C * (‖f v - f u‖ + ε / (C + 1) * ‖f v - f u‖) +
        ε / (C + 1) * ‖f v - f u‖ := h2.trans (add_le_add (h3.trans h4) hvg)
    _ = (C + (C + 1) * (ε / (C + 1))) * ‖f v - f u‖ := by ring
    _ = (C + ε) * ‖f v - f u‖ := by rw [hscale]

omit [FiniteDimensional ℝ E] in
/-- Directional difference quotients recover the ratio of the two
derivatives, without an approximation to either operator norm. -/
theorem tendsto_directional_norm_ratio
    (hf : HasFDerivAt f f' u) (hg : HasFDerivAt g g' u)
    (v : E) (hv : f' v ≠ 0) :
    Tendsto (fun t : ℝ => ENNReal.ofReal
      (‖g (u + t⁻¹ • v) - g u‖ / ‖f (u + t⁻¹ • v) - f u‖)) atTop
      (𝓝 (ENNReal.ofReal (‖g' v‖ / ‖f' v‖))) := by
  have hfl := hf.lim v (show Tendsto (fun t : ℝ => ‖t‖) atTop atTop from
    tendsto_norm_atTop_atTop)
  have hgl := hg.lim v (show Tendsto (fun t : ℝ => ‖t‖) atTop atTop from
    tendsto_norm_atTop_atTop)
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hgl.norm.div hfl.norm (norm_ne_zero_iff.mpr hv))
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp
  rw [norm_smul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr ht.ne')]

/-- The pointwise ratio slope of two differentiable maps is exactly the
supremum of their derivative ratios if the input derivative is injective. -/
theorem limsup_norm_ratio_eq_derivative_ratio
    (hf : HasFDerivAt f f' u) (hg : HasFDerivAt g g' u)
    (hinj : Function.Injective f') :
    limsup (fun v => ENNReal.ofReal (‖g v - g u‖ / ‖f v - f u‖)) (𝓝 u) =
      ⨆ v, ENNReal.ofReal (‖g' v‖ / ‖f' v‖) := by
  apply le_antisymm
  · let R : ℝ≥0∞ := ⨆ v, ENNReal.ofReal (‖g' v‖ / ‖f' v‖)
    change limsup _ _ ≤ R
    refine ENNReal.le_of_forall_pos_le_add fun ε hε hR => ?_
    have hlin : ∀ v, ‖g' v‖ ≤ R.toReal * ‖f' v‖ := by
      intro v
      by_cases hv : f' v = 0
      · have hv0 : v = 0 := hinj (by simpa using hv)
        simp [hv0]
      · have hb : ENNReal.ofReal (‖g' v‖ / ‖f' v‖) ≤ R :=
          le_iSup (fun w => ENNReal.ofReal (‖g' w‖ / ‖f' w‖)) v
        exact (div_le_iff₀ (norm_pos_iff.mpr hv)).mp
          ((ENNReal.ofReal_le_iff_le_toReal hR.ne).mp hb)
    have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
    have hlocal := eventually_norm_sub_le_mul_norm_sub hf hg hinj
      ENNReal.toReal_nonneg hlin hε'
    have hbound : ∀ᶠ v in 𝓝 u,
        ENNReal.ofReal (‖g v - g u‖ / ‖f v - f u‖) ≤
          ENNReal.ofReal (R.toReal + (ε : ℝ)) := by
      filter_upwards [hlocal] with v hv
      apply ENNReal.ofReal_le_ofReal
      by_cases hz : ‖f v - f u‖ = 0
      · simp only [hz, div_zero]
        positivity
      · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mpr hv
    calc
      limsup (fun v => ENNReal.ofReal (‖g v - g u‖ / ‖f v - f u‖)) (𝓝 u) ≤
          ENNReal.ofReal (R.toReal + (ε : ℝ)) := limsup_le_of_le (h := hbound)
      _ = R + ε := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ε.coe_nonneg,
          ENNReal.ofReal_toReal hR.ne, ENNReal.ofReal_coe_nnreal]
  · refine iSup_le fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    have hfv : f' v ≠ 0 := fun h => hv (hinj (by simpa using h))
    have hpath : Tendsto (fun t : ℝ => u + t⁻¹ • v) atTop (𝓝 u) := by
      simpa using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.smul (tendsto_const_nhds : Tendsto (fun _ : ℝ => v) atTop (𝓝 v)))
    refine le_limsup_of_le (h := ?_)
    intro b hb
    exact le_of_tendsto (tendsto_directional_norm_ratio hf hg v hfv) (hpath.eventually hb)

end DifferentialRatio

/-- Including the base point does not affect a nonnegative local supremum
when the value assigned to that point is zero. -/
theorem punctured_iInf_iSup_eq_limsup {X : Type*} [MetricSpace X]
    (s : Set X) (a : X) (h : X → ℝ≥0∞) (ha : h a = 0) :
    (⨅ (ε : ℝ) (_ : 0 < ε),
      ⨆ (b : X) (_ : b ∈ s) (_ : b ≠ a) (_ : dist a b < ε), h b) =
      limsup h (𝓝[s] a) := by
  rw [Metric.nhdsWithin_basis_ball.limsup_eq_iInf_iSup]
  congr 1
  funext ε
  congr 1
  funext hε
  apply le_antisymm
  · refine iSup_le fun b => iSup_le fun hb => iSup_le fun hba => iSup_le fun hdist => ?_
    exact le_iSup_of_le b (le_iSup_of_le ⟨by simpa [Metric.mem_ball, dist_comm] using hdist, hb⟩ le_rfl)
  · refine iSup_le fun b => iSup_le fun hb => ?_
    by_cases hba : b = a
    · simp [hba, ha]
    · exact le_iSup_of_le b (le_iSup_of_le hb.2 (le_iSup_of_le hba
        (le_iSup_of_le (by simpa [Metric.mem_ball, dist_comm] using hb.1) le_rfl)))

theorem angularDistance_self {A : Tensor ℝ d n}
    {a : Fin r → Tensor ℝ d n} (ha : Decomposes a A) : angularDistance r A A = 0 := by
  apply le_antisymm
  · calc
      angularDistance r A A ≤ edist (normalizedTuple a) (normalizedTuple a) :=
        iInf_le_of_le a (iInf_le_of_le ha
          (iInf_le_of_le a (iInf_le_of_le ha le_rfl)))
      _ = 0 := edist_self _
  · exact bot_le

theorem angularSlope_eq_limsup {A : Tensor ℝ d n}
    (hA : A ∈ identifiableRealSet d n r) :
    angularSlope r A = limsup (fun B => angularDistance r A B / edist A B)
      (𝓝[identifiableRealSet d n r] A) := by
  obtain ⟨a, ha⟩ := hA.1.1
  exact punctured_iInf_iSup_eq_limsup _ _ _ (by simp [angularDistance_self ha])

/-- The order-free angular metric slope is the derivative ratio of any
legitimate local embedded decomposition chart. -/
theorem angularSlope_eq_chart_derivative
    (c : DecompositionChart d n r)
    (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))) (hu : u ∈ c.chart.source) :
    angularSlope r (c.chart u).val =
      derivativeRatio (fderiv ℝ (fun v => (c.chart v).val) u)
        (fderiv ℝ (fun v => normalizedTuple (c.summands v)) u) := by
  have hsource : c.chart.source ∈ 𝓝 u := c.chart.open_source.mem_nhds hu
  have hf := ((c.input_smooth.differentiableOn (by norm_num)).differentiableAt hsource).hasFDerivAt
  have hg := ((c.output_smooth.differentiableOn (by norm_num)).differentiableAt hsource).hasFDerivAt
  have hmap : map (fun v => (c.chart v).val) (𝓝 u) =
      𝓝[identifiableRealSet d n r] (c.chart u).val := by
    change map (Subtype.val ∘ c.chart) (𝓝 u) = _
    rw [← map_map, c.chart.map_nhds_eq hu, map_nhds_subtype_val]
  rw [angularSlope_eq_limsup (c.chart u).property, ← hmap, ← limsup_comp]
  have hdist := eventually_angularDistance_eq_chart_edist c u hu
  have hratio : ∀ᶠ v in 𝓝 u,
      angularDistance r (c.chart u).val (c.chart v).val /
          edist (c.chart u).val (c.chart v).val =
      ENNReal.ofReal (‖normalizedTuple (c.summands v) - normalizedTuple (c.summands u)‖ /
          ‖(c.chart v).val - (c.chart u).val‖) := by
    filter_upwards [hsource, hdist] with v hv hdistv
    rw [hdistv]
    by_cases hvu : (c.chart v).val = (c.chart u).val
    · have heq : v = u := c.chart.injOn hv hu (Subtype.val_injective hvu)
      simp [heq]
    · simp only [edist_dist, dist_eq_norm']
      exact (ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hvu))).symm
  simp only [Function.comp_def]
  rw [limsup_congr hratio]
  exact limsup_norm_ratio_eq_derivative_ratio hf hg (c.input_injective_derivative u hu)

end NLA.TR06


end
end

-- NLA.Proofs.TR06.NormalizedGraphChartsRadial
section

/-! Actual regularity separates all normalized permutation branches: radial
variations imply linear independence of the genuine summand tensors. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.NormalizedGraphCharts
open scoped BigOperators
open NLA.TR06
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

theorem rankOneTangent_radial (j₀ : Fin d) (A : Tensor ℝ d n)
    (hA : NLA.Statements.TR06.RankOne A) (c : ℝ) :
    NLA.Statements.TR06.RankOneTangent A (c • A) := by
  classical
  obtain ⟨_hne,u,hu⟩ := hA
  let v : (j : Fin d) → Fin (n j) → ℝ := Function.update 0 j₀ (c • u j₀)
  refine ⟨u,v,hu,?_⟩
  rw [hu]
  ext q
  change c * (∏ k, u k (q k)) = ∑ j, ∏ k, if k=j then v k (q k) else u k (q k)
  rw [Finset.sum_eq_single j₀]
  · have h := congrArg (fun B : Tensor ℝ d n => B q) (pureTensor_smul_factor u j₀ c)
    change (∏ k, Function.update u j₀ (fun w => c * u j₀ w) k (q k)) =
      c * ∏ k, u k (q k) at h
    rw [← h]
    apply Finset.prod_congr rfl
    intro k _
    by_cases hk : k=j₀
    · subst k
      simp [v]
    · simp [v,Function.update_of_ne hk,hk]
  · intro j _ hj
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [v,Function.update_of_ne hj]
  · simp

theorem regularDecomposition_linearIndependent (j₀ : Fin d)
    (a : Fin r → Tensor ℝ d n) (ha : ∀ i, NLA.Statements.TR06.RankOne (a i))
    (hreg : NLA.Statements.TR06.RegularDecomposition a) : LinearIndependent ℝ a := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hsum i
  have hz := hreg (fun k => c k • a k)
    (fun k => rankOneTangent_radial j₀ (a k) (ha k) (c k)) hsum i
  exact (smul_eq_zero.mp hz).resolve_right (ha i).1

theorem chart_summands_linearIndependent (c : SmoothDecompositionChart d n r) (j₀ : Fin d)
    (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))) (hu : u ∈ c.chart.source) :
    LinearIndependent ℝ (c.summands u) :=
  regularDecomposition_linearIndependent j₀ (c.summands u)
    (fun i => (Model.rankOne_iff _).mpr ((c.decomposes u hu).1 i))
    (Model.chart_regularDecomposition c j₀ u hu)

theorem normalizedTuple_permutation_stabilizer (a : Fin r → Tensor ℝ d n)
    (ha : ∀ i, a i ≠ 0) (hli : LinearIndependent ℝ a) (σ : Equiv.Perm (Fin r))
    (heq : permuteAngular σ (normalizedTuple a) = normalizedTuple a) : σ = Equiv.refl _ := by
  apply Equiv.ext
  intro i
  apply hli.eq_of_smul_apply_eq_smul_apply (‖a (σ i)‖⁻¹) (‖a i‖⁻¹) (σ i) i
    (inv_ne_zero (norm_ne_zero_iff.mpr (ha (σ i))))
  ext q
  have h := congrArg (fun X : AngularOutput d n r => X (i,q)) heq
  simpa only [permuteAngular_apply,normalizedTuple,PiLp.smul_apply,smul_eq_mul,
    div_eq_mul_inv,mul_comm] using h

theorem chart_normalizedTuple_permutation_stabilizer
    (c : SmoothDecompositionChart d n r) (j₀ : Fin d)
    (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))) (hu : u ∈ c.chart.source)
    (σ : Equiv.Perm (Fin r))
    (heq : permuteAngular σ (normalizedTuple (c.summands u)) = normalizedTuple (c.summands u)) :
    σ = Equiv.refl _ :=
  normalizedTuple_permutation_stabilizer (c.summands u)
    (fun i => ((c.decomposes u hu).1 i).1) (chart_summands_linearIndependent c j₀ u hu) σ heq

end NLA.Proofs.TR06.NormalizedGraphCharts

end
end

-- NLA.Proofs.TR06.NormalizedGraphChartsSeparation
section

/-! Finite normalized permutation branches separate near every actual regular
point. The separating output cell and coordinate neighborhood are open. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.NormalizedGraphCharts
open scoped Topology
open Set Filter NLA.TR06
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

def outputCell (b : AngularOutput d n r) : Set (AngularOutput d n r) :=
  ⋂ σ : {σ : Equiv.Perm (Fin r) // σ ≠ Equiv.refl _},
    {y | dist y b < dist y (permuteAngular σ.val b)}

theorem isOpen_outputCell (b : AngularOutput d n r) : IsOpen (outputCell b) := by
  apply isOpen_iInter_of_finite
  intro σ
  exact isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

theorem self_mem_outputCell (b : AngularOutput d n r)
    (hfree : ∀ σ : Equiv.Perm (Fin r), permuteAngular σ b = b → σ = Equiv.refl _) :
    b ∈ outputCell b := by
  apply mem_iInter.mpr
  intro σ
  change dist b b < dist b (permuteAngular σ.val b)
  rw [dist_self]
  exact dist_pos.mpr (fun h => σ.property (hfree σ.val h.symm))

theorem exists_open_separating_neighborhood {H : Type*} [TopologicalSpace H]
    (f : H → AngularOutput d n r) (u : H) (hf : ContinuousAt f u)
    (hfree : ∀ σ : Equiv.Perm (Fin r), permuteAngular σ (f u) = f u → σ = Equiv.refl _) :
    ∃ W : Set H, IsOpen W ∧ u ∈ W ∧
      (∀ v ∈ W, f v ∈ outputCell (f u)) ∧
      (∀ v ∈ W, ∀ σ : Equiv.Perm (Fin r), σ ≠ Equiv.refl _ →
        permuteAngular σ (f v) ∉ outputCell (f u)) := by
  have hchosen : ∀ᶠ v in 𝓝 u, f v ∈ outputCell (f u) :=
    hf.preimage_mem_nhds ((isOpen_outputCell _).mem_nhds (self_mem_outputCell _ hfree))
  have hother : ∀ σ : {σ : Equiv.Perm (Fin r) // σ ≠ Equiv.refl _},
      ∀ᶠ v in 𝓝 u,
        dist (permuteAngular σ.val (f v)) (permuteAngular σ.val (f u)) <
          dist (permuteAngular σ.val (f v)) (f u) := by
    intro σ
    have hc := (permuteAngular σ.val).continuous.continuousAt.comp hf
    apply (hc.dist continuousAt_const).eventually_lt (hc.dist continuousAt_const)
    simpa only [Function.comp_apply,dist_self] using dist_pos.mpr (fun h => σ.property (hfree σ.val h))
  have hnear : {v | f v ∈ outputCell (f u) ∧
      ∀ σ : {σ : Equiv.Perm (Fin r) // σ ≠ Equiv.refl _},
        dist (permuteAngular σ.val (f v)) (permuteAngular σ.val (f u)) <
          dist (permuteAngular σ.val (f v)) (f u)} ∈ 𝓝 u :=
    hchosen.and (Filter.eventually_all.mpr hother)
  obtain ⟨W,hWsubset,hWopen,huW⟩ := mem_nhds_iff.mp hnear
  refine ⟨W,hWopen,huW,fun v hv => (hWsubset hv).1,?_⟩
  intro v hv σ hσ hcell
  have hcellσ := mem_iInter.mp hcell ⟨σ,hσ⟩
  exact (not_lt_of_gt ((hWsubset hv).2 ⟨σ,hσ⟩)) hcellσ

def permuteSmoothChart (c : SmoothDecompositionChart d n r) (σ : Equiv.Perm (Fin r)) :
    SmoothDecompositionChart d n r where
  chart := c.chart
  input_smooth := c.input_smooth
  input_injective_derivative := c.input_injective_derivative
  summands u := c.summands u ∘ σ
  decomposes u hu := decomposes_perm (c.decomposes u hu) σ
  summands_smooth i := c.summands_smooth (σ i)
  output_smooth := by
    simp only [normalizedTuple_perm]
    exact (permuteAngular σ).toContinuousLinearEquiv.contDiff.comp_contDiffOn c.output_smooth

end NLA.Proofs.TR06.NormalizedGraphCharts

end
end

-- NLA.TR06.GraphJacobian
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
open scoped RealInnerProductSpace BigOperators
namespace NLA.TR06

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- The actual paired map into the L2 product: its squared output norm is
`‖A x‖ ^ 2 + ‖B x‖ ^ 2`, not the maximum of the two output norms. -/
def pairedL2Map (A : E →L[ℝ] F) (B : E →L[ℝ] G) :
    E →L[ℝ] WithLp 2 (F × G) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ F G).symm.toContinuousLinearMap.comp (A.prod B)

/-- The graph map x ↦ (x, T x), in the genuine Hilbert product. -/
def graphL2Map (T : E →L[ℝ] F) : E →L[ℝ] WithLp 2 (E × F) :=
  pairedL2Map (ContinuousLinearMap.id ℝ E) T

/-- B after the inverse of A onto its actual range. The range norm is induced
from F. This is the same construction used by the frozen inducedDerivative. -/
def rangeInverseOperator (A : E →L[ℝ] F) (B : E →L[ℝ] G)
    (hA : Function.Injective A) : LinearMap.range A.toLinearMap →L[ℝ] G :=
  B.comp (LinearEquiv.ofInjective A.toLinearMap hA).toContinuousLinearEquiv.symm.toContinuousLinearMap

/-- In an orthonormal eigenbasis for T* T, the graph Gram matrix is diagonal
with entries one plus its nonnegative eigenvalues. -/
private theorem normDet_graphL2Map_sq (T : E →L[ℝ] F) :
    (graphL2Map T).toLinearMap.normDet ^ 2 =
      ∏ i, (1 + T.toLinearMap.isSymmetric_adjoint_comp_self.eigenvalues rfl i) := by
  let S := T.toLinearMap.adjoint ∘ₗ T.toLinearMap
  let hS : S.IsSymmetric := T.toLinearMap.isSymmetric_adjoint_comp_self
  let b := hS.eigenvectorBasis rfl
  let ev := hS.eigenvalues rfl
  have heig (i) : S (b i) = ev i • b i := hS.apply_eigenvectorBasis rfl i
  have hgram : Matrix.gram ℝ (fun i => graphL2Map T (b i)) =
      Matrix.diagonal (fun i => 1 + ev i) := by
    ext i j
    change ⟪b i, b j⟫ + ⟪T.toLinearMap (b i), T.toLinearMap (b j)⟫ =
      if i = j then 1 + ev i else 0
    rw [← T.toLinearMap.adjoint_inner_right (b i) (T.toLinearMap (b j))]
    change ⟪b i, b j⟫ + ⟪b i, S (b j)⟫ = _
    rw [heig, inner_smul_right, b.inner_eq_ite]
    by_cases hij : i = j <;> simp [hij]
  have hdet : (graphL2Map T).toLinearMap.normDet ^ 2 =
      (Matrix.gram ℝ (fun i => graphL2Map T (b i))).det := by
    simpa using (graphL2Map T).toLinearMap.normDet_sq_eq_det_gram b
  rw [hgram, Matrix.det_diagonal] at hdet
  exact hdet

/-- The operator norm is bounded by the genuine L2 graph-volume Jacobian,
including a zero-dimensional domain. No numerical certificate is used. -/
theorem opNorm_le_normDet_graphL2Map (T : E →L[ℝ] F) :
    ‖T‖ ≤ (graphL2Map T).toLinearMap.normDet := by
  let S := T.toLinearMap.adjoint ∘ₗ T.toLinearMap
  let hS : S.IsSymmetric := T.toLinearMap.isSymmetric_adjoint_comp_self
  let b := hS.eigenvectorBasis rfl
  let ev := hS.eigenvalues rfl
  let D := (graphL2Map T).toLinearMap.normDet
  have hD : 0 ≤ D := (graphL2Map T).toLinearMap.normDet_nonneg
  have hev (i) : 0 ≤ ev i := T.toLinearMap.isPositive_adjoint_comp_self.nonneg_eigenvalues rfl i
  have hDsq : D ^ 2 = ∏ i, (1 + ev i) := normDet_graphL2Map_sq T
  have hevle (i) : ev i ≤ D ^ 2 := by
    rw [hDsq]
    apply le_trans (show ev i ≤ 1 + ev i by linarith)
    simpa only [Finset.prod_singleton] using
      Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ {i})
        (fun j _ => by linarith [hev j] : ∀ j ∈ ({i} : Finset _), 0 ≤ 1 + ev j)
        (fun j _ _ => by linarith [hev j])
  have heig (i) : S (b i) = ev i • b i := hS.apply_eigenvectorBasis rfl i
  apply T.opNorm_le_bound hD
  intro x
  have hquad : ‖T x‖ ^ 2 = ∑ i, ev i * ⟪b i, x⟫ ^ 2 := by
    calc
      ‖T x‖ ^ 2 = ⟪x, S x⟫ := by
        change ‖T x‖ ^ 2 = ⟪x, T.toLinearMap.adjoint (T x)⟫
        rw [T.toLinearMap.adjoint_inner_right]
        change ‖T x‖ ^ 2 = ⟪T x, T x⟫
        exact (real_inner_self_eq_norm_sq (T x)).symm
      _ = ∑ i, ev i * ⟪b i, x⟫ ^ 2 := by
        rw [← b.sum_inner_mul_inner x (S x)]
        apply Finset.sum_congr rfl
        intro i _
        rw [← hS (b i) x, heig, inner_smul_left, real_inner_comm x (b i)]
        simp only [conj_trivial]
        ring
  have hsquare : ‖T x‖ ^ 2 ≤ (D * ‖x‖) ^ 2 := by
    rw [hquad, mul_pow, ← b.sum_sq_inner_right x, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hevle i) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))).mp hsquare

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
private theorem normDet_postcomp_linearIsometry (L : F →ₗᵢ[ℝ] G) (A : E →ₗ[ℝ] F) :
    (L.toLinearMap.comp A).normDet = A.normDet := by
  rw [LinearMap.normDet_comp]
  have heq : L.toLinearMap.domRestrict A.range =
      (L.comp A.range.subtypeₗᵢ).toLinearMap := rfl
  rw [heq, LinearIsometry.normDet_eq_one, one_mul]

-- Retain the independently reviewed finite-dimensional F interface; the proof
-- itself only needs the finite-dimensional range of A.
set_option linter.unusedSectionVars false in
/-- For an injective input differential, its volume Jacobian times the
induced angular operator norm is bounded by the L2 paired-map Jacobian. -/
theorem opNorm_rangeInverseOperator_mul_normDet_le
    (A : E →L[ℝ] F) (B : E →L[ℝ] G) (hA : Function.Injective A) :
    ‖rangeInverseOperator A B hA‖ * A.toLinearMap.normDet ≤
      (pairedL2Map A B).toLinearMap.normDet := by
  let e := LinearEquiv.ofInjective A.toLinearMap hA
  let T := rangeInverseOperator A B hA
  let inclusion : WithLp 2 (LinearMap.range A.toLinearMap × G) →ₗᵢ[ℝ] WithLp 2 (F × G) :=
    A.toLinearMap.range.subtypeₗᵢ.withLpProdMap 2 (LinearIsometry.id : G →ₗᵢ[ℝ] G)
  have hT (x : E) : T (e x) = B x := by
    simp [T, rangeInverseOperator, e]
  have hpaired : (pairedL2Map A B).toLinearMap =
      inclusion.toLinearMap.comp ((graphL2Map T).toLinearMap.comp e.toLinearMap) := by
    ext x
    change WithLp.toLp 2 (A x, B x) = WithLp.toLp 2 ((e x).val, T (e x))
    rw [hT]
    rfl
  have hdetA : e.toLinearMap.normDet = A.toLinearMap.normDet := by
    change A.toLinearMap.rangeRestrict.normDet = A.toLinearMap.normDet
    exact LinearMap.normDet_codRestrict _
  calc
    ‖T‖ * A.toLinearMap.normDet ≤ (graphL2Map T).toLinearMap.normDet * A.toLinearMap.normDet :=
      mul_le_mul_of_nonneg_right (opNorm_le_normDet_graphL2Map T) A.toLinearMap.normDet_nonneg
    _ = (pairedL2Map A B).toLinearMap.normDet := by
      rw [hpaired, normDet_postcomp_linearIsometry,
        LinearMap.normDet_comp_of_finrank_eq e.toLinearMap (graphL2Map T).toLinearMap e.finrank_eq,
        hdetA]

end NLA.TR06

end
end

-- NLA.Proofs.TR06.NormalizedGraphDefinitions
section

set_option autoImplicit false
noncomputable section
open Set

namespace NLA.Proofs.TR06
open NLA.TR06

/-- The genuine Hilbert product of input tensor and individually normalized
ordered summands. It has the sum-of-squared-norms metric. -/
abbrev NormalizedGraphAmbient (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :=
  WithLp 2 (Tensor ℝ d n × AngularOutput d n r)

def normalizedGraphPoint {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (A : Tensor ℝ d n) (a : Fin r → Tensor ℝ d n) : NormalizedGraphAmbient d n r :=
  WithLp.toLp 2 (A, normalizedTuple a)

/-- An open annulus larger than the closed-open annulus used in the Gaussian
estimate. Openness permits genuine smooth manifold charts at both of the
smaller annulus's boundaries. All ordered decomposition branches are retained. -/
def normalizedAnnularGraph (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    Set (NormalizedGraphAmbient d n r) :=
  {z | z.ofLp.1 ∈ smoothRegularSet d n r ∧
    (1 / 2 : ℝ) < ‖z.ofLp.1‖ ∧ ‖z.ofLp.1‖ < 3 ∧
    ∃ a : Fin r → Tensor ℝ d n,
      Decomposes a z.ofLp.1 ∧ z.ofLp.2 = normalizedTuple a}

end NLA.Proofs.TR06

end
end

-- NLA.TR06.Measurability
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
open scoped BigOperators
open Set MeasureTheory
namespace NLA.TR06

/-- A locally closed subset of a locally compact second-countable space has
Borel continuous image in a Hausdorff space, since that image is sigma compact. -/
private theorem measurableSet_image_locallyClosed
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {s : Set X} (hs : IsLocallyClosed s)
    {f : X → Y} (hf : Continuous f) : MeasurableSet (f '' s) := by
  let : LocallyCompactSpace s := hs.locallyCompactSpace
  have hsc : IsSigmaCompact s := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K, hK, hcover⟩ := hsc.image hf
  rw [← hcover]
  exact MeasurableSet.iUnion (fun j => (hK j).isClosed.measurableSet)

private abbrev Factors (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :=
  Fin r → (j : Fin d) → Fin (n j) → ℝ

private def factorTuple {d r : ℕ} {n : Fin d → ℕ} (u : Factors d n r) :
    Fin r → Tensor ℝ d n := fun i => pureTensor (u i)

private def factorSum {d r : ℕ} {n : Fin d → ℕ} (u : Factors d n r) :
    Tensor ℝ d n := ∑ i, factorTuple u i

private def nonzeroFactors (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    Set (Factors d n r) := {u | ∀ i, factorTuple u i ≠ 0}

private theorem continuous_factorTuple {d r : ℕ} {n : Fin d → ℕ} (i : Fin r) :
    Continuous (fun u : Factors d n r => factorTuple u i) := by
  unfold factorTuple pureTensor
  apply (PiLp.continuous_toLp 2 (fun _ : TensorIndex d n => ℝ)).comp
  apply continuous_pi
  intro q
  exact continuous_finsetProd _ (fun j _ =>
    (continuous_apply (q j)).comp ((continuous_apply j).comp (continuous_apply i)))

private theorem continuous_factorSum {d r : ℕ} {n : Fin d → ℕ} :
    Continuous (factorSum (d := d) (n := n) (r := r)) := by
  exact continuous_finsetSum _ (fun i _ => continuous_factorTuple i)

private theorem isOpen_nonzeroFactors (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    IsOpen (nonzeroFactors d n r) := by
  change IsOpen {u : Factors d n r | ∀ i, factorTuple u i ≠ 0}
  simp only [ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact (isClosed_eq (continuous_factorTuple i) continuous_const).isOpen_compl

private theorem factorSum_image_nonzeroFactors (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    factorSum '' nonzeroFactors d n r =
      {A : Tensor ℝ d n | ∃ a : Fin r → Tensor ℝ d n, Decomposes a A} := by
  classical
  ext A
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨factorTuple u, fun i => ⟨hu i, u i, rfl⟩, rfl⟩
  · rintro ⟨a, ha, hsum⟩
    choose u hu using fun i => (ha i).2
    have heq : factorTuple u = a := funext hu
    refine ⟨u, ?_, ?_⟩
    · intro i
      simpa only [heq] using (ha i).1
    · simpa only [factorSum, heq] using hsum

/-- The real locus admitting exactly this many nonzero pure summands is Borel;
this is not a claim about minimal tensor rank. -/
theorem measurableSet_decomposable (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    MeasurableSet {A : Tensor ℝ d n | ∃ a : Fin r → Tensor ℝ d n, Decomposes a A} := by
  rw [← factorSum_image_nonzeroFactors]
  exact measurableSet_image_locallyClosed
    (isOpen_nonzeroFactors d n r).isLocallyClosed continuous_factorSum

/-- The exact-rank locus is Borel without a genericity hypothesis. -/
theorem measurableSet_exactRank (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    MeasurableSet {A : Tensor ℝ d n | ExactRank r A} := by
  change MeasurableSet ({A | ∃ a : Fin r → Tensor ℝ d n, Decomposes a A} ∩
    {A | ∀ m < r, ¬ ∃ a : Fin m → Tensor ℝ d n, Decomposes a A})
  apply (measurableSet_decomposable d n r).inter
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    (measurableSet_decomposable d n m).compl

private def disagreeingFactors (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    Set (Factors d n r × Factors d n r) :=
  {uv | uv.1 ∈ nonzeroFactors d n r ∧ uv.2 ∈ nonzeroFactors d n r ∧
    ∀ σ : Equiv.Perm (Fin r), ¬ ∀ i, factorTuple uv.2 i = factorTuple uv.1 (σ i)}

private def equalSumFactors (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    Set (Factors d n r × Factors d n r) :=
  {uv | factorSum uv.1 = factorSum uv.2}

private theorem isOpen_disagreeingFactors (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    IsOpen (disagreeingFactors d n r) := by
  change IsOpen ((Prod.fst ⁻¹' nonzeroFactors d n r) ∩
    ((Prod.snd ⁻¹' nonzeroFactors d n r) ∩
      {uv | ∀ σ : Equiv.Perm (Fin r), ¬ ∀ i,
        factorTuple uv.2 i = factorTuple uv.1 (σ i)}))
  apply ((isOpen_nonzeroFactors d n r).preimage continuous_fst).inter
  apply ((isOpen_nonzeroFactors d n r).preimage continuous_snd).inter
  simp only [ofPred_forall]
  apply isOpen_iInter_of_finite
  intro σ
  have hc : IsClosed {uv : Factors d n r × Factors d n r |
      ∀ i, factorTuple uv.2 i = factorTuple uv.1 (σ i)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      ((continuous_factorTuple i).comp continuous_snd)
      ((continuous_factorTuple (σ i)).comp continuous_fst)
  exact hc.isOpen_compl

private theorem isClosed_equalSumFactors (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    IsClosed (equalSumFactors d n r) := by
  exact isClosed_eq (continuous_factorSum.comp continuous_fst)
    (continuous_factorSum.comp continuous_snd)

private theorem factorSum_image_nonidentifiable (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    (fun uv : Factors d n r × Factors d n r => factorSum uv.1) ''
      (equalSumFactors d n r ∩ disagreeingFactors d n r) =
      {A : Tensor ℝ d n | ¬ Identifiable r A} := by
  classical
  ext A
  constructor
  · rintro ⟨⟨u, v⟩, ⟨heq, hu, hv, hdis⟩, rfl⟩ hident
    obtain ⟨σ, hσ⟩ := hident (factorTuple u) (factorTuple v)
      ⟨fun i => ⟨hu i, u i, rfl⟩, rfl⟩
      ⟨fun i => ⟨hv i, v i, rfl⟩, heq.symm⟩
    exact hdis σ hσ
  · intro hident
    simp only [Identifiable, not_forall, not_exists] at hident
    obtain ⟨a, b, ha, hb, hdis⟩ := hident
    choose u hu using fun i => (ha.1 i).2
    choose v hv using fun i => (hb.1 i).2
    have hueq : factorTuple u = a := funext hu
    have hveq : factorTuple v = b := funext hv
    refine ⟨(u, v), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · change factorSum u = factorSum v
      simpa only [factorSum, hueq, hveq] using ha.2.trans hb.2.symm
    · intro i
      simpa only [hueq] using (ha.1 i).1
    · intro i
      simpa only [hveq] using (hb.1 i).1
    · simpa only [hueq, hveq, not_forall] using hdis
    · simpa only [factorSum, hueq] using ha.2

/-- Failure of uniqueness up to permutation is Borel, using two actual
nonzero factor tuples and every permutation, including in degenerate formats. -/
theorem measurableSet_nonidentifiable (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    MeasurableSet {A : Tensor ℝ d n | ¬ Identifiable r A} := by
  rw [← factorSum_image_nonidentifiable]
  exact measurableSet_image_locallyClosed
    ((isClosed_equalSumFactors d n r).isLocallyClosed.inter
      (isOpen_disagreeingFactors d n r).isLocallyClosed)
    (continuous_factorSum.comp continuous_fst)

/-- The full frozen sampling locus is Borel. This statement supplies no
regularity, dimension, induced-volume nullity, or integrability assumption. -/
theorem measurableSet_identifiableRealSet (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    MeasurableSet (identifiableRealSet d n r) := by
  classical
  have h := (measurableSet_exactRank d n r).diff (measurableSet_nonidentifiable d n r)
  convert h using 1
  ext A
  simp [identifiableRealSet]

end NLA.TR06

end
end

-- NLA.TR06.LocusMeasurability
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
open Set MeasureTheory
namespace NLA.TR06

variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

theorem regularSet_subset_identifiable :
    regularSet d n r ⊆ identifiableRealSet d n r := by
  rintro A ⟨c, u, hu, rfl⟩
  exact (c.chart u).property

theorem smoothRegularSet_subset_sourceSmoothSet :
    smoothRegularSet d n r ⊆ sourceSmoothSet d n r := by
  rintro A ⟨c, u, hu, hA⟩
  exact ⟨c.toSourceSmoothChart, u, hu, hA⟩

theorem smoothRegularSet_subset_identifiable :
    smoothRegularSet d n r ⊆ identifiableRealSet d n r :=
  smoothRegularSet_subset_sourceSmoothSet.trans sourceSmoothSet_subset_identifiable

/-- Actual open chart targets show relative openness; no assertion that an
uncountable union of Borel sets is Borel is used. -/
theorem regularSet_relatively_open :
    IsOpen {A : identifiableRealSet d n r | A.val ∈ regularSet d n r} := by
  rw [isOpen_iff_mem_nhds]
  rintro A ⟨c, u, hu, heq⟩
  have heq' : c.chart u = A := Subtype.ext heq
  have htarget : A ∈ c.chart.target := heq' ▸ c.chart.map_source hu
  filter_upwards [c.chart.open_target.mem_nhds htarget] with B hB
  exact ⟨c, c.chart.symm B, c.chart.map_target hB,
    congrArg Subtype.val (c.chart.right_inv hB)⟩

theorem smoothRegularSet_relatively_open :
    IsOpen {A : identifiableRealSet d n r | A.val ∈ smoothRegularSet d n r} := by
  rw [isOpen_iff_mem_nhds]
  rintro A ⟨c, u, hu, heq⟩
  have heq' : c.chart u = A := Subtype.ext heq
  have htarget : A ∈ c.chart.target := heq' ▸ c.chart.map_source hu
  filter_upwards [c.chart.open_target.mem_nhds htarget] with B hB
  exact ⟨c, c.chart.symm B, c.chart.map_target hB,
    congrArg Subtype.val (c.chart.right_inv hB)⟩

private theorem measurableSet_of_relative_open {s t : Set (Tensor ℝ d n)}
    (hs : MeasurableSet s) (hts : t ⊆ s)
    (ht : IsOpen {A : s | A.val ∈ t}) : MeasurableSet t := by
  have hmeas := hs.subtype_image ht.measurableSet
  have heq : Subtype.val '' {A : s | A.val ∈ t} = t := by
    ext A
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact hB
    · intro hA
      exact ⟨⟨A, hts hA⟩, hA, rfl⟩
  rwa [heq] at hmeas

/-- Borel measurability of the full C1 decomposition-chart locus. -/
theorem measurableSet_regularSet (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    MeasurableSet (regularSet d n r) :=
  measurableSet_of_relative_open (measurableSet_identifiableRealSet d n r)
    regularSet_subset_identifiable regularSet_relatively_open

/-- Borel measurability of the source's smooth identifiable input locus. -/
theorem measurableSet_sourceSmoothSet (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    MeasurableSet (sourceSmoothSet d n r) :=
  measurableSet_of_relative_open (measurableSet_identifiableRealSet d n r)
    sourceSmoothSet_subset_identifiable sourceSmoothSet_relatively_open

/-- Borel measurability of the locus with smooth decomposition charts. No
existence, full-measure, or volume correspondence conclusion is asserted. -/
theorem measurableSet_smoothRegularSet (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    MeasurableSet (smoothRegularSet d n r) :=
  measurableSet_of_relative_open (measurableSet_identifiableRealSet d n r)
    smoothRegularSet_subset_identifiable smoothRegularSet_relatively_open

end NLA.TR06

end
end

-- NLA.Proofs.TR06.NormalizedGraphChartsBasic
section

/-! Actual projections, branch smoothness, and branch alignment for the
normalized graph in its literal Hilbert ambient product. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.NormalizedGraphCharts
open scoped Topology
open Set NLA.TR06
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

def inputProjection : NormalizedGraphAmbient d n r →L[ℝ] Tensor ℝ d n :=
  (ContinuousLinearMap.fst ℝ (Tensor ℝ d n) (AngularOutput d n r)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Tensor ℝ d n) (AngularOutput d n r)).toContinuousLinearMap

def outputProjection : NormalizedGraphAmbient d n r →L[ℝ] AngularOutput d n r :=
  (ContinuousLinearMap.snd ℝ (Tensor ℝ d n) (AngularOutput d n r)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Tensor ℝ d n) (AngularOutput d n r)).toContinuousLinearMap

def graphInput (z : normalizedAnnularGraph d n r) : identifiableRealSet d n r :=
  ⟨z.val.ofLp.1,smoothRegularSet_subset_identifiable z.property.1⟩

theorem continuous_graphInput : Continuous (graphInput (d := d) (n := n) (r := r)) :=
  ((inputProjection (d := d) (n := n) (r := r)).continuous.comp continuous_subtype_val).subtype_mk _

theorem continuous_graphOutput : Continuous (fun z : normalizedAnnularGraph d n r => z.val.ofLp.2) :=
  (outputProjection (d := d) (n := n) (r := r)).continuous.comp continuous_subtype_val

def branchMap (c : SmoothDecompositionChart d n r)
    (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))) : NormalizedGraphAmbient d n r :=
  normalizedGraphPoint (c.chart u).val (c.summands u)

theorem contDiffOn_branchMap (c : SmoothDecompositionChart d n r) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (branchMap c) c.chart.source :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Tensor ℝ d n) (AngularOutput d n r)).symm.contDiff.comp_contDiffOn
    (c.input_smooth.prodMk c.output_smooth)

theorem branchMap_mem_graph (c : SmoothDecompositionChart d n r)
    (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))) (hu : u ∈ c.chart.source)
    (hann : (1/2 : ℝ) < ‖(c.chart u).val‖ ∧ ‖(c.chart u).val‖ < 3) :
    branchMap c u ∈ normalizedAnnularGraph d n r :=
  ⟨⟨c,u,hu,rfl⟩,hann.1,hann.2,c.summands u,c.decomposes u hu,rfl⟩

theorem exists_aligned_chart (z : normalizedAnnularGraph d n r) :
    ∃ (c : SmoothDecompositionChart d n r)
      (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))),
      u ∈ c.chart.source ∧ branchMap c u = z.val := by
  obtain ⟨hreg,_hl,_hu,a,ha,hout⟩ := z.property
  obtain ⟨c,u,hu,hcu⟩ := hreg
  have ha' : Decomposes a (c.chart u).val := by rwa [hcu]
  obtain ⟨σ,hσ⟩ := (c.chart u).property.2 (c.summands u) a (c.decomposes u hu) ha'
  refine ⟨permuteSmoothChart c σ,u,hu,?_⟩
  apply (WithLp.ofLp_injective (p := 2))
  apply Prod.ext
  · exact hcu
  · change normalizedTuple (c.summands u ∘ σ) = z.val.ofLp.2
    rw [hout]
    congr 1
    exact (funext hσ).symm

end NLA.Proofs.TR06.NormalizedGraphCharts

end
end

-- NLA.Proofs.TR06.NormalizedGraphCharts
section

/-! Genuine smooth embedded charts in the whole normalized annular graph.
All finite ordered permutation branches are retained and locally separated. -/
set_option autoImplicit false
noncomputable section
namespace NLA.Proofs.TR06.NormalizedGraphCharts
open scoped Topology
open Set Filter NLA.TR06
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

theorem lift_chart (c : SmoothDecompositionChart d n r) (j₀ : Fin d)
    (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))) (hu : u ∈ c.chart.source)
    (hann : (1/2 : ℝ) < ‖(c.chart u).val‖ ∧ ‖(c.chart u).val‖ < 3) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (expectedDimension d n r)))
        (normalizedAnnularGraph d n r),
      u ∈ e.source ∧ e.source ⊆ c.chart.source ∧
      (∀ v ∈ e.source, (e v).val = branchMap c v) ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v => (e v).val) e.source ∧
      (∀ v ∈ e.source, Function.Injective (fderiv ℝ (fun w => (e w).val.ofLp.1) v)) ∧
      (∀ v ∈ e.source, Function.Injective (fderiv ℝ (fun w => (e w).val) v)) := by
  classical
  let E := EuclideanSpace ℝ (Fin (expectedDimension d n r))
  let out := fun v : E => normalizedTuple (c.summands v)
  have hcont : ContinuousAt out u := c.output_smooth.continuousOn.continuousAt
    (c.chart.open_source.mem_nhds hu)
  have hfree : ∀ σ : Equiv.Perm (Fin r), permuteAngular σ (out u) = out u → σ = Equiv.refl _ :=
    fun σ heq => chart_normalizedTuple_permutation_stabilizer c j₀ u hu σ heq
  obtain ⟨N,hN,huN,hchosen,hother⟩ := exists_open_separating_neighborhood out u hcont hfree
  let V : Set E := c.chart.source ∩
    {v | (1/2 : ℝ) < ‖(c.chart v).val‖ ∧ ‖(c.chart v).val‖ < 3}
  have hV : IsOpen V := c.input_smooth.continuousOn.isOpen_inter_preimage c.chart.open_source
    ((isOpen_lt (continuous_const (y := (1/2 : ℝ))) continuous_norm).inter (isOpen_lt continuous_norm (continuous_const (y := (3 : ℝ)))))
  let W := N ∩ V
  have hW : IsOpen W := hN.inter hV
  have huW : u ∈ W := ⟨huN,hu,hann⟩
  have hWs : W ⊆ c.chart.source := fun _ h => h.2.1
  have hannW (v : E) (hv : v ∈ W) : (1/2 : ℝ) < ‖(c.chart v).val‖ ∧ ‖(c.chart v).val‖ < 3 := hv.2.2
  let I : Set (identifiableRealSet d n r) := c.chart '' W
  have hI : IsOpen I := c.chart.isOpen_image_of_subset_source hW hWs
  let T : Set (normalizedAnnularGraph d n r) := graphInput ⁻¹' I ∩
    (fun z => z.val.ofLp.2) ⁻¹' outputCell (out u)
  have hT : IsOpen T := (hI.preimage continuous_graphInput).inter
    ((isOpen_outputCell _).preimage continuous_graphOutput)
  have htarget (z : normalizedAnnularGraph d n r) (hz : z ∈ T) :
      ∃ v ∈ W, branchMap c v = z.val := by
    obtain ⟨v,hv,hinput⟩ := hz.1
    have hinputval : (c.chart v).val = z.val.ofLp.1 := congrArg Subtype.val hinput
    obtain ⟨a,ha,hout⟩ := z.property.2.2.2
    have ha' : Decomposes a (c.chart v).val := by rwa [hinputval]
    obtain ⟨σ,hσ⟩ := (c.chart v).property.2 (c.summands v) a (c.decomposes v (hWs hv)) ha'
    have heq : z.val.ofLp.2 = permuteAngular σ (out v) := by
      rw [hout,← normalizedTuple_perm]
      congr 1
      exact funext hσ
    have hσid : σ = Equiv.refl _ := by
      by_contra hσne
      apply hother v hv.1 σ hσne
      rw [← heq]
      exact hz.2
    refine ⟨v,hv,?_⟩
    apply WithLp.ofLp_injective (p := 2)
    apply Prod.ext hinputval
    change out v = z.val.ofLp.2
    rw [heq,hσid]
    rfl
  let z₀ : normalizedAnnularGraph d n r :=
    ⟨branchMap c u,branchMap_mem_graph c u hu hann⟩
  let φ : E → normalizedAnnularGraph d n r := fun v =>
    if hv : v ∈ W then ⟨branchMap c v,branchMap_mem_graph c v (hWs hv) (hannW v hv)⟩ else z₀
  have hφval (v : E) (hv : v ∈ W) : (φ v).val = branchMap c v := by simp only [φ,dif_pos hv]
  have hφinput (v : E) (hv : v ∈ W) : graphInput (φ v) = c.chart v := by
    apply Subtype.ext
    change (φ v).val.ofLp.1 = (c.chart v).val
    rw [hφval v hv]
    rfl
  have hφtarget (v : E) (hv : v ∈ W) : φ v ∈ T := by
    constructor
    · change graphInput (φ v) ∈ I
      rw [hφinput v hv]
      exact ⟨v,hv,rfl⟩
    · change (φ v).val.ofLp.2 ∈ outputCell (out u)
      rw [hφval v hv]
      exact hchosen v hv.1
  let ψ : normalizedAnnularGraph d n r → E := fun z => c.chart.symm (graphInput z)
  have hψφ (v : E) (hv : v ∈ W) : ψ (φ v) = v := by
    change c.chart.symm (graphInput (φ v)) = v
    rw [hφinput v hv]
    exact c.chart.left_inv (hWs hv)
  have hψtarget (z : normalizedAnnularGraph d n r) (hz : z ∈ T) : ψ z ∈ W := by
    obtain ⟨v,hv,hvz⟩ := htarget z hz
    have hzφ : z = φ v := Subtype.ext (hvz.symm.trans (hφval v hv).symm)
    rw [hzφ,hψφ v hv]
    exact hv
  have hφψ (z : normalizedAnnularGraph d n r) (hz : z ∈ T) : φ (ψ z) = z := by
    obtain ⟨v,hv,hvz⟩ := htarget z hz
    have hzφ : z = φ v := Subtype.ext (hvz.symm.trans (hφval v hv).symm)
    rw [hzφ,hψφ v hv]
  have hφsmooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v => (φ v).val) W :=
    ((contDiffOn_branchMap c).mono hWs).congr hφval
  have hφcont : ContinuousOn φ W :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hφsmooth.continuousOn
  have hψcont : ContinuousOn ψ T := by
    apply c.chart.continuousOn_symm.comp continuous_graphInput.continuousOn
    intro z hz
    obtain ⟨v,hv,hinput⟩ := hz.1
    rw [← hinput]
    exact c.chart.map_source (hWs hv)
  let e : OpenPartialHomeomorph E (normalizedAnnularGraph d n r) :=
    { toFun := φ
      invFun := ψ
      source := W
      target := T
      map_source' := hφtarget
      map_target' := hψtarget
      left_inv' := hψφ
      right_inv' := hφψ
      continuousOn_toFun := hφcont
      continuousOn_invFun := hψcont
      open_source := hW
      open_target := hT }
  have hinputinj (v : E) (hv : v ∈ W) :
      Function.Injective (fderiv ℝ (fun y => (φ y).val.ofLp.1) v) := by
    have heq : (fun y => (φ y).val.ofLp.1) =ᶠ[𝓝 v] fun y => (c.chart y).val := by
      filter_upwards [hW.mem_nhds hv] with y hy
      rw [hφval y hy]
      rfl
    rw [heq.fderiv_eq]
    exact c.input_injective_derivative v (hWs hv)
  refine ⟨e,huW,hWs,hφval,hφsmooth,hinputinj,?_⟩
  intro v hv
  have hdiff : DifferentiableAt ℝ (fun y => (φ y).val) v :=
    ((hφsmooth.of_le (by simp)).contDiffAt (hW.mem_nhds hv)).differentiableAt one_ne_zero
  have hchain := ((inputProjection (d := d) (n := n) (r := r)).hasFDerivAt.comp v hdiff.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => (φ y).val.ofLp.1) v =
    inputProjection.comp (fderiv ℝ (fun y => (φ y).val) v) at hchain
  intro x y hxy
  apply hinputinj v hv
  rw [hchain]
  exact congrArg inputProjection hxy

theorem exists_normalizedGraph_chart (hd : 0 < d) (z : normalizedAnnularGraph d n r) :
    ∃ (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (expectedDimension d n r)))
        (normalizedAnnularGraph d n r))
      (u : EuclideanSpace ℝ (Fin (expectedDimension d n r))),
      u ∈ e.source ∧ e u = z ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v => (e v).val) e.source ∧
      (∀ v ∈ e.source, Function.Injective (fderiv ℝ (fun w => (e w).val.ofLp.1) v)) ∧
      (∀ v ∈ e.source, Function.Injective (fderiv ℝ (fun w => (e w).val) v)) ∧
      ∃ c : SmoothDecompositionChart d n r, e.source ⊆ c.chart.source ∧
        ∀ v ∈ e.source, (e v).val = normalizedGraphPoint (c.chart v).val (c.summands v) := by
  obtain ⟨c,u,hu,hcu⟩ := exists_aligned_chart z
  have hann : (1/2 : ℝ) < ‖(c.chart u).val‖ ∧ ‖(c.chart u).val‖ < 3 := by
    have hinput := congrArg (fun X : NormalizedGraphAmbient d n r => X.ofLp.1) hcu
    change (c.chart u).val = z.val.ofLp.1 at hinput
    rw [hinput]
    exact ⟨z.property.2.1,z.property.2.2.1⟩
  obtain ⟨e,hue,hes,heq,hsm,hproj,hfull⟩ := lift_chart c ⟨0,hd⟩ u hu hann
  exact ⟨e,u,hue,Subtype.ext ((heq u hue).trans hcu),hsm,hproj,hfull,c,hes,heq⟩

end NLA.Proofs.TR06.NormalizedGraphCharts

end
end

-- NLA.TR06.NormDet
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants
Department of Computing and Mathematical Sciences, California Institute of Technology.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal MeasureTheory
open MeasureTheory Set

namespace NLA.TR06.Area

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Rectangular Jacobian expressed as the square root of the Gram determinant. -/
theorem normDet_eq_sqrt (A : E →L[ℝ] F) :
    A.toLinearMap.normDet = Real.sqrt (A.adjoint.comp A).det := by
  rw [← A.normDet_sq]
  exact (Real.sqrt_sq A.toLinearMap.normDet_nonneg).symm

/-- The rectangular Jacobian varies continuously with the derivative. -/
theorem continuous_normDet :
    Continuous (fun A : E →L[ℝ] F => A.toLinearMap.normDet) := by
  simp_rw [normDet_eq_sqrt]
  exact Real.continuous_sqrt.comp (ContinuousLinearMap.continuous_det.comp
    (Continuous.clm_comp ContinuousLinearMap.adjoint.continuous continuous_id))


end NLA.TR06.Area

end
end

-- NLA.TR06.Rectangular
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants
Department of Computing and Mathematical Sciences, California Institute of Technology.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal MeasureTheory NNReal
open MeasureTheory Set Function

namespace NLA.TR06.Area

section Hausdorff
variable {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {K : ℝ≥0} {f : X → Y} {s : Set X}

/-- The normalized Euclidean Hausdorff measure has the usual Lipschitz bound. -/
theorem euclidean_image_le_of_lipschitzOn (h : LipschitzOnWith K f s) (m : ℕ) :
    μHE[m] (f '' s) ≤ (K : ℝ≥0∞) ^ m * μHE[m] s := by
  have h' := h.hausdorffMeasure_image_le (show (0 : ℝ) ≤ m by positivity)
  simp only [ENNReal.rpow_natCast] at h'
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
    Measure.nnreal_smul_coe_apply]
  calc
    _ ≤ _ * ((K : ℝ≥0∞) ^ m * μH[(m : ℝ)] s) := by gcongr
    _ = _ := by ring

/-- Anti-Lipschitz lower bound, in Euclidean normalization. -/
theorem euclidean_le_image_of_antilipschitz (h : AntilipschitzWith K f) (m : ℕ) :
    μHE[m] s ≤ (K : ℝ≥0∞) ^ m * μHE[m] (f '' s) := by
  have h' := h.le_hausdorffMeasure_image (show (0 : ℝ) ≤ m by positivity) s
  simp only [ENNReal.rpow_natCast] at h'
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
    Measure.nnreal_smul_coe_apply]
  calc
    _ ≤ _ * ((K : ℝ≥0∞) ^ m * μH[(m : ℝ)] (f '' s)) := by gcongr
    _ = _ := by ring

/-- A lower bound also applies to a map restricted to an arbitrary subset. -/
theorem euclidean_le_image_of_antilipschitzOn
    (h : AntilipschitzWith K (s.domRestrict f)) (m : ℕ) :
    μHE[m] s ≤ (K : ℝ≥0∞) ^ m * μHE[m] (f '' s) := by
  have h' := euclidean_le_image_of_antilipschitz (s := Set.univ) h m
  have hsource : (μHE[m] : Measure s) Set.univ = (μHE[m] : Measure X) s := by
    have hval := (isometry_subtype_coe : Isometry (Subtype.val : s → X)).euclideanHausdorffMeasure_image (d := m) Set.univ
    simpa only [Set.image_univ, Subtype.range_coe_subtype, ofPred_mem_eq] using hval.symm
  have himage : s.domRestrict f '' Set.univ = f '' s := by
    ext y
    simp only [mem_image, mem_univ, true_and, domRestrict_apply, Subtype.exists, exists_prop]
  rw [hsource, himage] at h'
  exact h'

end Hausdorff

section Approximation
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : E →L[ℝ] F} {f : E → F} {s : Set E} {δ K : ℝ≥0}

/-- After reparameterization by an injective linear map, the approximation
error becomes a relative metric error. No inverse on the full codomain is used. -/
theorem approximation_image_norm_bounds
    (hA : Injective A) (hK : AntilipschitzWith K A)
    (hf : ApproximatesLinearOn f A s δ)
    {x y : F} (hx : x ∈ A '' s) (hy : y ∈ A '' s) :
    (1 - (δ : ℝ) * K) * ‖x - y‖ ≤
        ‖f (invFun A x) - f (invFun A y)‖ ∧
    ‖f (invFun A x) - f (invFun A y)‖ ≤
        (1 + (δ : ℝ) * K) * ‖x - y‖ := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [(leftInverse_invFun hA) a, (leftInverse_invFun hA) b]
  have herror := hf a ha b hb
  have hdist : ‖a - b‖ ≤ (K : ℝ) * ‖A a - A b‖ := by
    simpa only [dist_eq_norm] using hK.le_mul_dist a b
  have he : ‖f a - f b - (A a - A b)‖ ≤ (δ : ℝ) * K * ‖A a - A b‖ := by
    rw [map_sub] at herror
    nlinarith [mul_le_mul_of_nonneg_left hdist (show (0 : ℝ) ≤ δ from δ.2)]
  constructor
  · have htri : ‖A a - A b‖ ≤ ‖f a - f b‖ + ‖f a - f b - (A a - A b)‖ := by
      exact norm_le_norm_add_norm_sub (f a - f b) (A a - A b)
    nlinarith
  · have htri : ‖f a - f b‖ ≤ ‖A a - A b‖ + ‖f a - f b - (A a - A b)‖ :=
      by simpa only [norm_sub_rev] using (norm_le_norm_add_norm_sub (A a - A b) (f a - f b))
    nlinarith

/-- Upper metric bound on the reparameterized image. -/
theorem approximation_image_lipschitz
    (hA : Injective A) (hK : AntilipschitzWith K A)
    (hf : ApproximatesLinearOn f A s δ) :
    LipschitzOnWith (1 + δ * K) (fun x => f (invFun A x)) (A '' s) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa only [dist_eq_norm, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul] using
    (approximation_image_norm_bounds hA hK hf hx hy).2

/-- Lower metric bound on the reparameterized image. -/
theorem approximation_image_antilipschitz
    (hA : Injective A) (hK : AntilipschitzWith K A)
    (hf : ApproximatesLinearOn f A s δ) (hδ : δ * K < 1) :
    AntilipschitzWith (1 - δ * K)⁻¹
      (fun x : A '' s => f (invFun A x.val)) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  have h := (approximation_image_norm_bounds hA hK hf x.property y.property).1
  have hpos : 0 < (1 : ℝ) - δ * K := by exact sub_pos.mpr (show (δ : ℝ) * K < 1 by exact_mod_cast hδ)
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, NNReal.coe_inv,
    NNReal.coe_sub hδ.le, NNReal.coe_one, NNReal.coe_mul]
  exact (le_inv_mul_iff₀ hpos).2 h

end Approximation

section Volume
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  {A : E →L[ℝ] F} {f : E → F} {s : Set E} {δ K : ℝ≥0}

/-- Upper rectangular volume estimate near an injective linear map. -/
theorem approximation_euclidean_image_le
    (hA : Injective A) (hK : AntilipschitzWith K A)
    (hf : ApproximatesLinearOn f A s δ) :
    μHE[Module.finrank ℝ E] (f '' s) ≤
      ((1 + δ * K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E *
        (ENNReal.ofReal A.toLinearMap.normDet * volume s) := by
  have h := euclidean_image_le_of_lipschitzOn
    (approximation_image_lipschitz hA hK hf) (Module.finrank ℝ E)
  have himage : (fun x => f (invFun A x)) '' (A '' s) = f '' s := by
    rw [image_image]
    congr 1
    funext x
    rw [leftInverse_invFun hA x]
  rw [himage] at h
  have hlinear : μHE[Module.finrank ℝ E] (A '' s) =
      ENNReal.ofReal A.toLinearMap.normDet * volume s :=
    A.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume s
  rw [hlinear] at h
  exact h

/-- Lower rectangular volume estimate, in a form valid also for infinite volume. -/
theorem approximation_le_euclidean_image
    (hA : Injective A) (hK : AntilipschitzWith K A)
    (hf : ApproximatesLinearOn f A s δ) (hδ : δ * K < 1) :
    ENNReal.ofReal A.toLinearMap.normDet * volume s ≤
      (((1 - δ * K)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E *
        μHE[Module.finrank ℝ E] (f '' s) := by
  have h := euclidean_le_image_of_antilipschitzOn
    (s := A '' s) (f := fun x => f (invFun A x))
    (approximation_image_antilipschitz hA hK hf hδ) (Module.finrank ℝ E)
  have himage : (fun x => f (invFun A x)) '' (A '' s) = f '' s := by
    rw [image_image]
    congr 1
    funext x
    rw [leftInverse_invFun hA x]
  rw [himage] at h
  have hlinear : μHE[Module.finrank ℝ E] (A '' s) =
      ENNReal.ofReal A.toLinearMap.normDet * volume s :=
    A.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume s
  rw [hlinear] at h
  exact h

/-- Symmetric sandwich lower bound with no divisions by a measured set. -/
theorem approximation_euclidean_image_lower
    (hA : Injective A) (hK : AntilipschitzWith K A)
    (hf : ApproximatesLinearOn f A s δ) (hδ : δ * K < 1) :
    ((1 - δ * K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E *
        (ENNReal.ofReal A.toLinearMap.normDet * volume s) ≤
      μHE[Module.finrank ℝ E] (f '' s) := by
  have hq : (1 - δ * K : ℝ≥0) ≠ 0 := ne_of_gt (tsub_pos_of_lt hδ)
  have h := approximation_le_euclidean_image hA hK hf hδ
  rw [ENNReal.coe_inv hq, ← ENNReal.inv_pow] at h
  have hzero : (((1 - δ * K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E)⁻¹ ≠ 0 := by simp
  have htop : (((1 - δ * K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E)⁻¹ ≠ ⊤ := by
    apply ENNReal.inv_ne_top.mpr
    exact pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hq)
  have hh := (ENNReal.inv_mul_le_iff hzero htop).mpr h
  simpa only [inv_inv] using hh

end Volume



end NLA.TR06.Area

end
end

-- NLA.TR06.LocalVolume
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants
Department of Computing and Mathematical Sciences, California Institute of Technology.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal MeasureTheory NNReal Topology
open MeasureTheory Set Function Filter

namespace NLA.TR06.Area

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/-- Sharp local upper estimate for a rectangular injective linearization. -/
theorem euclidean_image_le_mul_of_normDet_lt (A : E →L[ℝ] F)
    (hA : Injective A) {c : ℝ≥0} (hc : ENNReal.ofReal A.toLinearMap.normDet < c) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), ∀ (s : Set E) (f : E → F),
      ApproximatesLinearOn f A s δ →
        μHE[Module.finrank ℝ E] (f '' s) ≤ c * volume s := by
  obtain ⟨K, _hKpos, hK⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hA
  let j : ℝ≥0 := Real.toNNReal A.toLinearMap.normDet
  have hjc : j < c := by
    change (j : ℝ≥0∞) < c at hc
    exact ENNReal.coe_lt_coe.mp hc
  have hlim : Tendsto (fun δ : ℝ≥0 => (1 + δ * K) ^ Module.finrank ℝ E * j)
      (𝓝 0) (𝓝 j) := by
    simpa only [zero_mul, add_zero, one_pow, one_mul] using
      (show Continuous (fun δ : ℝ≥0 => (1 + δ * K) ^ Module.finrank ℝ E * j) by fun_prop).tendsto 0
  have hevent := (tendsto_order.1 hlim).2 c hjc
  filter_upwards [hevent.filter_mono nhdsWithin_le_nhds] with δ hδ s f hf
  have hcoef : ((1 + δ * K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E *
      ENNReal.ofReal A.toLinearMap.normDet ≤ c := by
    change ((1 + δ * K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E * (j : ℝ≥0∞) ≤ c
    exact_mod_cast hδ.le
  calc
    _ ≤ ((1 + δ * K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E *
        (ENNReal.ofReal A.toLinearMap.normDet * volume s) :=
      approximation_euclidean_image_le hA hK hf
    _ = (((1 + δ * K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E *
        ENNReal.ofReal A.toLinearMap.normDet) * volume s := by rw [mul_assoc]
    _ ≤ _ := by gcongr

/-- Sharp local lower estimate for a rectangular injective linearization. -/
theorem mul_le_euclidean_image_of_lt_normDet (A : E →L[ℝ] F)
    (hA : Injective A) {c : ℝ≥0} (hc : (c : ℝ≥0∞) < ENNReal.ofReal A.toLinearMap.normDet) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), ∀ (s : Set E) (f : E → F),
      ApproximatesLinearOn f A s δ →
        (c : ℝ≥0∞) * volume s ≤ μHE[Module.finrank ℝ E] (f '' s) := by
  obtain ⟨K, _hKpos, hK⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hA
  let j : ℝ≥0 := Real.toNNReal A.toLinearMap.normDet
  have hjc : c < j := by
    change (c : ℝ≥0∞) < j at hc
    exact ENNReal.coe_lt_coe.mp hc
  have hlim : Tendsto (fun δ : ℝ≥0 => (1 - δ * K) ^ Module.finrank ℝ E * j)
      (𝓝 0) (𝓝 j) := by
    simpa only [zero_mul, tsub_zero, one_pow, one_mul] using
      (show Continuous (fun δ : ℝ≥0 => (1 - δ * K) ^ Module.finrank ℝ E * j) by fun_prop).tendsto 0
  have hevent := (tendsto_order.1 hlim).1 c hjc
  have hsmall : ∀ᶠ δ : ℝ≥0 in 𝓝 0, δ * K < 1 := by
    have hlimK : Tendsto (fun δ : ℝ≥0 => δ * K) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq, zero_mul] using (continuous_id.mul_const K).tendsto 0
    exact (tendsto_order.1 hlimK).2 1 zero_lt_one
  filter_upwards [hevent.filter_mono nhdsWithin_le_nhds,
    hsmall.filter_mono nhdsWithin_le_nhds] with δ hδ hδK s f hf
  have hcoef : (c : ℝ≥0∞) ≤ ((1 - δ * K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E *
      ENNReal.ofReal A.toLinearMap.normDet := by
    change (c : ℝ≥0∞) ≤ ((1 - δ * K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E * (j : ℝ≥0∞)
    exact_mod_cast hδ.le
  calc
    _ ≤ (((1 - δ * K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E *
        ENNReal.ofReal A.toLinearMap.normDet) * volume s := by gcongr
    _ = ((1 - δ * K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E *
        (ENNReal.ofReal A.toLinearMap.normDet * volume s) := by rw [mul_assoc]
    _ ≤ _ := approximation_euclidean_image_lower hA hK hf hδK


end NLA.TR06.Area

end
end

-- NLA.TR06.Density
section
/-
Copyright (c) 2022 Sébastien Gouëzel. All rights reserved.
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, George Stepaniants
Formalization affiliation: Department of Computing and Mathematical Sciences,
California Institute of Technology.

The density-point derivative estimate below generalizes Mathlib's
MeasureTheory/Function/Jacobian.lean to a different codomain. Its original
proof is due to Sébastien Gouëzel; its domain-volume argument is unchanged.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal MeasureTheory NNReal Topology Pointwise
open MeasureTheory MeasureTheory.Measure Set Function Filter Metric

namespace NLA.TR06.Area

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  {s : Set E} {f : E → F}
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem approximation_norm_fderiv_sub_le {A : E →L[ℝ] F} {δ : ℝ≥0}
    (hf : ApproximatesLinearOn f A s δ) (hs : MeasurableSet s) (f' : E → E →L[ℝ] F)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) : ∀ᵐ x ∂μ.restrict s, ‖f' x - A‖₊ ≤ δ := by
  /- The conclusion will hold at the Lebesgue density points of `s` (which have full measure).
    At such a point `x`, for any `z` and any `ε > 0` one has for small `r`
    that `{x} + r • closedBall z ε` intersects `s`. At a point `y` in the intersection,
    `f y - f x` is close both to `f' x (r z)` (by differentiability) and to `A (r z)`
    (by linear approximation), so these two quantities are close, i.e., `(f' x - A) z` is small. -/
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div μ s, ae_restrict_mem hs]
  -- start from a Lebesgue density point `x`, belonging to `s`.
  intro x hx xs
  -- consider an arbitrary vector `z`.
  apply ContinuousLinearMap.opNorm_le_bound _ δ.2 fun z => ?_
  -- to show that `‖(f' x - A) z‖ ≤ δ ‖z‖`, it suffices to do it up to some error that vanishes
  -- asymptotically in terms of `ε > 0`.
  suffices H : ∀ ε, 0 < ε → ‖(f' x - A) z‖ ≤ (δ + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ε by
    have :
      Tendsto (fun ε : ℝ => ((δ : ℝ) + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ε) (𝓝[>] 0)
        (𝓝 ((δ + 0) * (‖z‖ + 0) + ‖f' x - A‖ * 0)) :=
      Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
    simp only [add_zero, mul_zero] at this
    apply le_of_tendsto_of_tendsto tendsto_const_nhds this
    filter_upwards [self_mem_nhdsWithin]
    exact H
  -- fix a positive `ε`.
  intro ε εpos
  -- for small enough `r`, the rescaled ball `r • closedBall z ε` intersects `s`, as `x` is a
  -- density point
  have B₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ), (s ∩ ({x} + r • closedBall z ε)).Nonempty :=
    eventually_nonempty_inter_smul_of_density_one μ s x hx _ measurableSet_closedBall
      (measure_closedBall_pos μ z εpos).ne'
  obtain ⟨ρ, ρpos, hρ⟩ :
    ∃ ρ > 0, ball x ρ ∩ s ⊆ {y : E | ‖f y - f x - (f' x) (y - x)‖ ≤ ε * ‖y - x‖} :=
    mem_nhdsWithin_iff.1 ((hf' x xs).isLittleO.def εpos)
  -- for small enough `r`, the rescaled ball `r • closedBall z ε` is included in the set where
  -- `f y - f x` is well approximated by `f' x (y - x)`.
  have B₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ), {x} + r • closedBall z ε ⊆ ball x ρ := by
    apply nhdsWithin_le_nhds
    exact eventually_singleton_add_smul_subset isBounded_closedBall (ball_mem_nhds x ρpos)
  -- fix a small positive `r` satisfying the above properties, as well as a corresponding `y`.
  obtain ⟨r, ⟨y, ⟨ys, hy⟩⟩, rρ, rpos⟩ :
    ∃ r : ℝ,
      (s ∩ ({x} + r • closedBall z ε)).Nonempty ∧ {x} + r • closedBall z ε ⊆ ball x ρ ∧ 0 < r :=
    (B₁.and (B₂.and self_mem_nhdsWithin)).exists
  -- write `y = x + r a` with `a ∈ closedBall z ε`.
  obtain ⟨a, az, ya⟩ : ∃ a, a ∈ closedBall z ε ∧ y = x + r • a := by
    simp only [mem_smul_set, image_add_left, mem_preimage, singleton_add] at hy
    rcases hy with ⟨a, az, ha⟩
    exact ⟨a, az, by simp only [ha, add_neg_cancel_left]⟩
  have norm_a : ‖a‖ ≤ ‖z‖ + ε :=
    calc
      ‖a‖ = ‖z + (a - z)‖ := by simp only [add_sub_cancel]
      _ ≤ ‖z‖ + ‖a - z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + ε := by grw [mem_closedBall_iff_norm.1 az]
  -- use the approximation properties to control `(f' x - A) a`, and then `(f' x - A) z` as `z` is
  -- close to `a`.
  have I : r * ‖(f' x - A) a‖ ≤ r * (δ + ε) * (‖z‖ + ε) :=
    calc
      r * ‖(f' x - A) a‖ = ‖(f' x - A) (r • a)‖ := by
        simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg rpos.le]
      _ = ‖f y - f x - A (y - x) - (f y - f x - (f' x) (y - x))‖ := by
        simp only [ya, add_sub_cancel_left, sub_sub_sub_cancel_left, FunLike.coe_sub,
          Pi.sub_apply, map_smul, smul_sub]
      _ ≤ ‖f y - f x - A (y - x)‖ + ‖f y - f x - (f' x) (y - x)‖ := norm_sub_le _ _
      _ ≤ δ * ‖y - x‖ + ε * ‖y - x‖ := (add_le_add (hf _ ys _ xs) (hρ ⟨rρ hy, ys⟩))
      _ = r * (δ + ε) * ‖a‖ := by
        simp only [ya, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg rpos.le]
        ring
      _ ≤ r * (δ + ε) * (‖z‖ + ε) := by gcongr
  calc
    ‖(f' x - A) z‖ = ‖(f' x - A) a + (f' x - A) (z - a)‖ := by
      congr 1
      simp only [FunLike.coe_sub, map_sub, Pi.sub_apply]
      abel
    _ ≤ ‖(f' x - A) a‖ + ‖(f' x - A) (z - a)‖ := norm_add_le _ _
    _ ≤ (δ + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ‖z - a‖ := by
      apply add_le_add
      · rw [mul_assoc] at I; exact (mul_le_mul_iff_right₀ rpos).1 I
      · apply ContinuousLinearMap.le_opNorm
    _ ≤ (δ + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ε := by
      rw [mem_closedBall_iff_norm'] at az
      gcongr



end NLA.TR06.Area

end
end

-- NLA.TR06.Radius
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants
Department of Computing and Mathematical Sciences, California Institute of Technology.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal MeasureTheory NNReal Topology
open MeasureTheory Set Function Filter Metric

namespace NLA.TR06.Area

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/-- One radius controls both volume distortion and variation of the rectangular
Jacobian. All volume statements concern arbitrary subsets, including infinite ones. -/
theorem exists_volume_radius (A : E →L[ℝ] F) (hA : Injective A)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧
      (∀ B : E →L[ℝ] F, ‖B - A‖ ≤ δ →
        |B.toLinearMap.normDet - A.toLinearMap.normDet| ≤ ε) ∧
      (∀ (s : Set E) (g : E → F), ApproximatesLinearOn g A s δ →
        μHE[Module.finrank ℝ E] (g '' s) ≤
          (ENNReal.ofReal A.toLinearMap.normDet + ε) * volume s) ∧
      (∀ (s : Set E) (g : E → F), ApproximatesLinearOn g A s δ →
        ENNReal.ofReal A.toLinearMap.normDet * volume s ≤
          μHE[Module.finrank ℝ E] (g '' s) + ε * volume s) := by
  let j : ℝ≥0 := Real.toNNReal A.toLinearMap.normDet
  have hjne : A.toLinearMap.normDet ≠ 0 := by
    exact ((A.toLinearMap.normDet_ne_zero_tfae).out 2 1).mp (LinearMap.ker_eq_bot.mpr hA)
  have hjpos : 0 < j := Real.toNNReal_pos.mpr (lt_of_le_of_ne
    A.toLinearMap.normDet_nonneg (Ne.symm hjne))
  have hupper : ENNReal.ofReal A.toLinearMap.normDet < (j + ε : ℝ≥0) := by
    change (j : ℝ≥0∞) < (j + ε : ℝ≥0)
    exact_mod_cast lt_add_of_pos_right j hε
  have hlower : ((j - ε : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal A.toLinearMap.normDet := by
    change ((j - ε : ℝ≥0) : ℝ≥0∞) < j
    exact_mod_cast tsub_lt_self hjpos hε
  obtain ⟨δ₀, hU, hL, hδ₀⟩ :=
    ((euclidean_image_le_mul_of_normDet_lt A hA hupper).and
      ((mul_le_euclidean_image_of_lt_normDet A hA hlower).and self_mem_nhdsWithin)).exists
  change 0 < δ₀ at hδ₀
  obtain ⟨δ₁, hδ₁, hclose⟩ := continuousAt_iff.mp
    (continuous_normDet (E := E) (F := F)).continuousAt (ε : ℝ) (by exact_mod_cast hε)
  let δ₂ : ℝ≥0 := ⟨δ₁ / 2, (half_pos hδ₁).le⟩
  refine ⟨min δ₀ δ₂, lt_min hδ₀ (half_pos hδ₁), ?_, ?_, ?_⟩
  · intro B hB
    apply le_of_lt
    apply hclose
    rw [dist_eq_norm]
    have hB₂ : ‖B - A‖ ≤ (δ₂ : ℝ) := hB.trans (by exact_mod_cast min_le_right δ₀ δ₂)
    exact hB₂.trans_lt (half_lt_self hδ₁)
  · intro s g hg
    have h := hU s g (hg.mono_num (min_le_left _ _))
    change μHE[Module.finrank ℝ E] (g '' s) ≤ ((j : ℝ≥0∞) + ε) * volume s
    simpa only [ENNReal.coe_add] using h
  · intro s g hg
    by_cases hs : volume s = ⊤
    · simp [hs, hε.ne']
    have h := hL s g (hg.mono_num (min_le_left _ _))
    change ((j - ε : ℝ≥0) : ℝ≥0∞) * volume s ≤ _ at h
    rw [ENNReal.coe_sub, ENNReal.sub_mul, tsub_le_iff_right] at h
    · exact h
    · simp only [hs, imp_true_iff, ne_eq, not_false_eq_true]


end NLA.TR06.Area

end
end

-- NLA.TR06.Area
section
/-
Copyright (c) 2022 Sébastien Gouëzel. All rights reserved.
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, George Stepaniants
Formalization affiliation: Department of Computing and Mathematical Sciences,
California Institute of Technology.

The partition-and-integration assembly adapts Mathlib's
MeasureTheory/Function/Jacobian.lean (Sébastien Gouëzel). Its new local
rectangular estimates use Hausdorff distortion, not ambient thickenings.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal MeasureTheory NNReal Topology Function
open MeasureTheory MeasureTheory.Measure Set Function Filter Metric

namespace NLA.TR06.Area

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  {s : Set E} {f : E → F} {f' : E → E →L[ℝ] F}

local notation "ν" => (μHE[Module.finrank ℝ E] : Measure F)
local notation "μ" => (volume : Measure E)

omit [FiniteDimensional ℝ F] in
lemma image_measurable (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hf : InjOn f s) :
    MeasurableSet (f '' s) :=
  hs.image_of_continuousOn_injOn (fun x hx => (hf' x hx).continuousWithinAt) hf

/-- Both rectangular area inequalities, with a vanishing domain-volume error. -/
theorem area_estimates_aux (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hfi : ∀ x ∈ s, Injective (f' x)) (hf : InjOn f s)
    {ε : ℝ≥0} (εpos : 0 < ε) :
    ν (f '' s) ≤ (∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet ∂μ) + 2 * ε * μ s ∧
    (∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet ∂μ) ≤ ν (f '' s) + 2 * ε * μ s := by
  classical
  rcases eq_empty_or_nonempty s with rfl | hsn
  · simp
  have hradius : ∀ A : E →L[ℝ] F, ∃ δ : ℝ≥0, 0 < δ ∧ (Injective A →
      (∀ B : E →L[ℝ] F, ‖B - A‖ ≤ δ →
        |B.toLinearMap.normDet - A.toLinearMap.normDet| ≤ ε) ∧
      (∀ (t : Set E) (g : E → F), ApproximatesLinearOn g A t δ →
        ν (g '' t) ≤ (ENNReal.ofReal A.toLinearMap.normDet + ε) * μ t) ∧
      (∀ (t : Set E) (g : E → F), ApproximatesLinearOn g A t δ →
        ENNReal.ofReal A.toLinearMap.normDet * μ t ≤ ν (g '' t) + ε * μ t)) := by
    intro A
    by_cases hA : Injective A
    · obtain ⟨δ, hp, hclose, hupper, hlower⟩ := exists_volume_radius A hA εpos
      exact ⟨δ, hp, fun _ => ⟨hclose, hupper, hlower⟩⟩
    · exact ⟨1, zero_lt_one, fun h => (hA h).elim⟩
  choose δ hδpos hδ using hradius
  obtain ⟨t, A, t_disj, t_meas, t_cover, ht, hsample⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s f' hf' δ
      (fun A => (hδpos A).ne')
  have hAi (n : ℕ) : Injective (A n) := by
    obtain ⟨y, hy, hAy⟩ := hsample hsn n
    rw [hAy]
    exact hfi y hy
  have s_eq : s = ⋃ n, s ∩ t n := by
    rw [← inter_iUnion, inter_eq_self_of_subset_left t_cover]
  constructor
  · calc
      ν (f '' s) ≤ ν (⋃ n, f '' (s ∩ t n)) := by
        apply measure_mono
        rw [← image_iUnion, ← inter_iUnion]
        exact Set.image_mono (subset_inter Subset.rfl t_cover)
      _ ≤ ∑' n, ν (f '' (s ∩ t n)) := measure_iUnion_le _
      _ ≤ ∑' n, (ENNReal.ofReal (A n).toLinearMap.normDet + ε) * μ (s ∩ t n) := by
        apply ENNReal.tsum_le_tsum fun n => ?_
        apply (hδ (A n) (hAi n)).2.1
        exact ht n
      _ = ∑' n, ∫⁻ _ in s ∩ t n, ENNReal.ofReal (A n).toLinearMap.normDet + ε ∂μ := by
        simp only [lintegral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter]
      _ ≤ ∑' n, ∫⁻ x in s ∩ t n, ENNReal.ofReal (f' x).toLinearMap.normDet + 2 * ε ∂μ := by
        apply ENNReal.tsum_le_tsum fun n => ?_
        apply lintegral_mono_ae
        filter_upwards [approximation_norm_fderiv_sub_le μ (ht n) (hs.inter (t_meas n)) f' fun x hx =>
            (hf' x hx.1).mono inter_subset_left]
        intro x hx
        have I : (A n).toLinearMap.normDet ≤ (f' x).toLinearMap.normDet + ε := by
          have hb := (hδ (A n) (hAi n)).1 _ hx
          linarith [(abs_le.mp hb).1]
        calc
          ENNReal.ofReal (A n).toLinearMap.normDet + ε ≤ ENNReal.ofReal ((f' x).toLinearMap.normDet + ε) + ε := by gcongr
          _ = ENNReal.ofReal (f' x).toLinearMap.normDet + 2 * ε := by
            simp only [ENNReal.ofReal_add, LinearMap.normDet_nonneg, two_mul, add_assoc, NNReal.zero_le_coe,
              ENNReal.ofReal_coe_nnreal]
      _ = ∫⁻ x in ⋃ n, s ∩ t n, ENNReal.ofReal (f' x).toLinearMap.normDet + 2 * ε ∂μ := by
        have M : ∀ n : ℕ, MeasurableSet (s ∩ t n) := fun n => hs.inter (t_meas n)
        rw [lintegral_iUnion M]
        exact pairwise_disjoint_mono t_disj fun n => inter_subset_right
      _ = ∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet + 2 * ε ∂μ := by
        rw [← inter_iUnion, inter_eq_self_of_subset_left t_cover]
      _ = (∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet ∂μ) + 2 * ε * μ s := by
        simp only [lintegral_add_right' _ aemeasurable_const, setLIntegral_const]
  · calc
      (∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet ∂μ) =
          ∑' n, ∫⁻ x in s ∩ t n, ENNReal.ofReal (f' x).toLinearMap.normDet ∂μ := by
        conv_lhs => rw [s_eq]
        rw [lintegral_iUnion]
        · exact fun n => hs.inter (t_meas n)
        · exact pairwise_disjoint_mono t_disj fun n => inter_subset_right
      _ ≤ ∑' n, ∫⁻ _ in s ∩ t n, ENNReal.ofReal (A n).toLinearMap.normDet + ε ∂μ := by
        apply ENNReal.tsum_le_tsum fun n => ?_
        apply lintegral_mono_ae
        filter_upwards [approximation_norm_fderiv_sub_le μ (ht n) (hs.inter (t_meas n)) f' fun x hx =>
            (hf' x hx.1).mono inter_subset_left]
        intro x hx
        have I : (f' x).toLinearMap.normDet ≤ (A n).toLinearMap.normDet + ε := by
          have hb := (hδ (A n) (hAi n)).1 _ hx
          linarith [(abs_le.mp hb).2]
        calc
          ENNReal.ofReal (f' x).toLinearMap.normDet ≤ ENNReal.ofReal ((A n).toLinearMap.normDet + ε) :=
            ENNReal.ofReal_le_ofReal I
          _ = ENNReal.ofReal (A n).toLinearMap.normDet + ε := by
            simp only [ENNReal.ofReal_add, LinearMap.normDet_nonneg, NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
      _ = ∑' n, (ENNReal.ofReal (A n).toLinearMap.normDet * μ (s ∩ t n) + ε * μ (s ∩ t n)) := by
        simp only [setLIntegral_const, lintegral_add_right _ measurable_const]
      _ ≤ ∑' n, (ν (f '' (s ∩ t n)) + ε * μ (s ∩ t n) + ε * μ (s ∩ t n)) := by
        gcongr
        exact (hδ (A _) (hAi _)).2.2 _ _ (ht _)
      _ = ν (f '' s) + 2 * ε * μ s := by
        conv_rhs => rw [s_eq]
        rw [image_iUnion, measure_iUnion]; rotate_left
        · intro i j hij
          apply Disjoint.image _ hf inter_subset_left inter_subset_left
          exact Disjoint.mono inter_subset_right inter_subset_right (t_disj hij)
        · intro i
          exact
            image_measurable (hs.inter (t_meas i))
              (fun x hx => (hf' x hx.1).mono inter_subset_left)
              (hf.mono inter_subset_left)
        rw [measure_iUnion]; rotate_left
        · exact pairwise_disjoint_mono t_disj fun i => inter_subset_right
        · exact fun i => hs.inter (t_meas i)
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
        congr 1
        ext1 i
        rw [mul_assoc, two_mul, add_assoc]

/-- Exact area on a finite-volume measurable set for an injective immersion. -/
theorem area_finite (hs : MeasurableSet s) (hfinite : μ s ≠ ⊤)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hfi : ∀ x ∈ s, Injective (f' x)) (hf : InjOn f s) :
    ν (f '' s) = ∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet ∂μ := by
  have hlim (a : ℝ≥0∞) :
      Tendsto (fun ε : ℝ≥0 => a + 2 * ε * μ s) (𝓝[>] 0) (𝓝 a) := by
    have h : Tendsto (fun ε : ℝ≥0 => a + 2 * ε * μ s) (𝓝[>] 0)
        (𝓝 (a + 2 * (0 : ℝ≥0) * μ s)) := by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      refine tendsto_const_nhds.add ?_
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr hfinite)
      exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_coe.2 tendsto_id)
        (Or.inr ENNReal.coe_ne_top)
    simpa only [add_zero, zero_mul, mul_zero, ENNReal.coe_zero] using h
  apply le_antisymm
  · apply ge_of_tendsto (hlim _)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (area_estimates_aux hs hf' hfi hf hε).1
  · apply ge_of_tendsto (hlim _)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (area_estimates_aux hs hf' hfi hf hε).2

/-- Rectangular area formula for an injective differentiable immersion on a
measurable set. Domain and codomain may have different finite dimensions. -/
theorem immersion_area (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hfi : ∀ x ∈ s, Injective (f' x)) (hf : InjOn f s) :
    ν (f '' s) = ∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet ∂μ := by
  let u n := disjointed (spanningSets μ) n
  have u_meas : ∀ n, MeasurableSet (u n) := by
    intro n
    apply MeasurableSet.disjointed fun i => ?_
    exact measurableSet_spanningSets μ i
  have A : s = ⋃ n, s ∩ u n := by
    rw [← inter_iUnion, iUnion_disjointed, iUnion_spanningSets, inter_univ]
  calc
    ν (f '' s) = ∑' n, ν (f '' (s ∩ u n)) := by
      conv_lhs => rw [A, image_iUnion]
      rw [measure_iUnion]
      · intro i j hij
        apply Disjoint.image _ hf inter_subset_left inter_subset_left
        exact Disjoint.mono inter_subset_right inter_subset_right
          (disjoint_disjointed _ hij)
      · intro i
        exact image_measurable (hs.inter (u_meas i))
          (fun x hx => (hf' x hx.1).mono inter_subset_left)
          (hf.mono inter_subset_left)
    _ = ∑' n, ∫⁻ x in s ∩ u n, ENNReal.ofReal (f' x).toLinearMap.normDet ∂μ := by
      congr 1
      funext n
      apply area_finite (hs.inter (u_meas n))
      · have hbound : μ (u n) < ⊤ :=
          lt_of_le_of_lt (measure_mono (disjointed_subset _ _))
            (measure_spanningSets_lt_top μ n)
        exact ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) hbound)
      · exact fun x hx => (hf' x hx.1).mono inter_subset_left
      · exact fun x hx => hfi x hx.1
      · exact hf.mono inter_subset_left
    _ = ∫⁻ x in s, ENNReal.ofReal (f' x).toLinearMap.normDet ∂μ := by
      conv_rhs => rw [A]
      rw [lintegral_iUnion]
      · intro n; exact hs.inter (u_meas n)
      · exact pairwise_disjoint_mono (disjoint_disjointed _) fun n => inter_subset_right



end NLA.TR06.Area

namespace NLA.TR06

/-- Euclidean Hausdorff volume is exactly the induced chart volume, with its
actual rectangular Jacobian. This is the unchanged reviewed Challenge target. -/
theorem induced_volume_chart {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (c : DecompositionChart d n r)
    (s : Set (EuclideanSpace ℝ (Fin (expectedDimension d n r))))
    (hs : MeasurableSet s) (hsub : s ⊆ c.chart.source) :
    (μHE[expectedDimension d n r] : Measure (Tensor ℝ d n))
      ((fun v => (c.chart v).val) '' s) =
    ∫⁻ v in s,
      ENNReal.ofReal ((fderiv ℝ (fun w => (c.chart w).val) v).toLinearMap.normDet) := by
  have hf' : ∀ v ∈ s, HasFDerivWithinAt (fun w => (c.chart w).val)
      (fderiv ℝ (fun w => (c.chart w).val) v) s v := by
    intro v hv
    exact ((c.input_smooth.contDiffAt (c.chart.open_source.mem_nhds (hsub hv))).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hfi : ∀ v ∈ s, Function.Injective (fderiv ℝ (fun w => (c.chart w).val) v) :=
    fun v hv => c.input_injective_derivative v (hsub hv)
  have hf : Set.InjOn (fun v => (c.chart v).val) s := by
    intro x hx y hy hxy
    exact c.chart.injOn (hsub hx) (hsub hy) (Subtype.ext hxy)
  simpa only [finrank_euclideanSpace, Fintype.card_fin] using
    Area.immersion_area hs hf' hfi hf


end NLA.TR06

end
end

-- NLA.TR06.ProjectionAtlasDefinitions
section
/-
Proposed statement C only, before implementation or independent approval.
No theorem asserting this proposition is declared here.
Formalization: George Stepaniants, Department of Computing and Mathematical
Sciences, California Institute of Technology.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal MeasureTheory NNReal
open MeasureTheory Set Function Metric

namespace NLA.TR06.Area.Proposed

abbrev Euclid (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- Coordinate restriction, with the Euclidean norm on both spaces. -/
def coordProjection {m N : ℕ} (σ : Fin m ↪ Fin N) (z : Euclid N) : Euclid m :=
  WithLp.toLp 2 (fun i => z (σ i))

/-- An actual embedded smooth manifold, given by smooth embedding charts.
This is an intermediate geometric predicate, not a replacement tensor model. -/
def HasSmoothEmbeddedCharts {N : ℕ} (m : ℕ) (S : Set (Euclid N)) : Prop :=
  ∀ z : S, ∃ c : OpenPartialHomeomorph (Euclid m) S,
    z ∈ c.target ∧
    ContDiffOn ℝ 1 (fun u => (c u).val) c.source ∧
    ∀ u ∈ c.source, Function.Injective (fderiv ℝ (fun v => (c v).val) u)

/-- The projection is injective on an ambient neighborhood within S.
This uses only quantification over real coordinates and a radius, so polynomial
first-order definability requires no separate definability theorem for tangents. -/
def ProjectionLocallyInjectiveSet {m N : ℕ} (S : Set (Euclid N))
    (σ : Fin m ↪ Fin N) : Set (Euclid N) :=
  {z | z ∈ S ∧ ∃ ε : ℝ, 0 < ε ∧ Set.InjOn (coordProjection σ) (S ∩ ball z ε)}

/-- Exact proposed boundary C. This is a proposition definition, not a proved
lemma or an axiom. Every projection family is finite, while branch covers may
be countable. The branch images partition the actual S. -/
def UniformProjectionAtlasStatement : Prop :=
  ∀ (m N : ℕ) (S : Set (Euclid N)), m ≤ N → HasSmoothEmbeddedCharts m S →
  ∃ (K : ℝ≥0)
    (t : (Fin m ↪ Fin N) → ℕ → Set (Euclid m))
    (f : (Fin m ↪ Fin N) → ℕ → Euclid m → Euclid N),
    0 < K ∧
    (∀ σ j, MeasurableSet (t σ j)) ∧
    (∀ σ j, LipschitzOnWith K (f σ j) (t σ j)) ∧
    (∀ σ j, ∀ x ∈ t σ j, coordProjection σ (f σ j x) = x) ∧
    (∀ σ j, f σ j '' t σ j ⊆ ProjectionLocallyInjectiveSet S σ) ∧
    Pairwise (Disjoint on fun q : (Fin m ↪ Fin N) × ℕ => f q.1 q.2 '' t q.1 q.2) ∧
    S = ⋃ σ, ⋃ j, f σ j '' t σ j



end NLA.TR06.Area.Proposed

end
end

-- NLA.TR06.ProjectionLinear
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants
Department of Computing and Mathematical Sciences, California Institute of Technology.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal MeasureTheory NNReal
open MeasureTheory Set Function Metric Module Matrix Submodule

namespace NLA.TR06.Area.Proposed

/-- An injective rectangular matrix has an invertible coordinate-row restriction.
The proof extracts a basis from its spanning row family, without Cauchy–Binet. -/
theorem matrix_exists_injective_row_restriction {m N : ℕ}
    (A : Matrix (Fin N) (Fin m) ℝ) (hA : Injective A.mulVec) :
    ∃ σ : Fin m ↪ Fin N, Injective (A.submatrix σ id).mulVec := by
  classical
  have hspan : Submodule.span ℝ (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← A.rank_eq_finrank_span_row]
    rw [← Matrix.finrank_range_mulVecLin]
    exact LinearMap.finrank_range_of_inj (f := A.mulVecLin) hA
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ A.row
  let : Fintype κ := Fintype.ofInjective a ha
  let b : Basis κ ℝ (Fin m → ℝ) := Basis.mk hli (by rw [hsp, hspan])
  have hcard : Fintype.card κ = m := by
    simpa using (Module.finrank_eq_card_basis b).symm
  let e : κ ≃ Fin m := Fintype.equivFinOfCardEq hcard
  let σ : Fin m ↪ Fin N := ⟨a ∘ e.symm, ha.comp e.symm.injective⟩
  refine ⟨σ, Matrix.mulVec_injective_iff_isUnit.mpr ?_⟩
  apply Matrix.linearIndependent_rows_iff_isUnit.mp
  exact hli.comp e.symm e.symm.injective

/-- Coordinate restriction as a continuous linear map. -/
def coordProjectionL {m N : ℕ} (σ : Fin m ↪ Fin N) : Euclid N →L[ℝ] Euclid m :=
  (show Euclid N →ₗ[ℝ] Euclid m from
    { toFun := coordProjection σ
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }).toContinuousLinearMap

@[simp] theorem coordProjectionL_apply {m N : ℕ} (σ : Fin m ↪ Fin N) (x : Euclid N) :
    coordProjectionL σ x = coordProjection σ x := rfl

/-- Every injective Euclidean linear map admits an injective coordinate projection. -/
theorem exists_injective_coordinate_projection {m N : ℕ}
    (A : Euclid m →L[ℝ] Euclid N) (hA : Injective A) :
    ∃ σ : Fin m ↪ Fin N, Injective ((coordProjectionL σ).comp A) := by
  classical
  let e := EuclideanSpace.equiv (Fin m) ℝ
  let g := EuclideanSpace.equiv (Fin N) ℝ
  let B := g.toLinearMap.comp (A.toLinearMap.comp e.symm.toLinearMap)
  let M := LinearMap.toMatrix' B
  have hM : Injective M.mulVec := by
    have hB : Injective B := g.injective.comp (hA.comp e.symm.injective)
    intro x y hxy
    apply hB
    simpa only [M, LinearMap.toMatrix'_mulVec] using hxy
  obtain ⟨σ, hσ⟩ := matrix_exists_injective_row_restriction M hM
  refine ⟨σ, ?_⟩
  intro x y hxy
  apply e.injective
  apply hσ
  ext i
  have hi := congrArg (fun z : Euclid m => z i) hxy
  change (M *ᵥ e x) (σ i) = (M *ᵥ e y) (σ i)
  simp only [M, LinearMap.toMatrix'_mulVec, B, LinearMap.comp_apply]
  change (A (e.symm (e x))) (σ i) = (A (e.symm (e y))) (σ i)
  rw [e.symm_apply_apply, e.symm_apply_apply]
  exact hi


end NLA.TR06.Area.Proposed

end
end

-- NLA.TR06.ProjectionCompact
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants
Department of Computing and Mathematical Sciences, California Institute of Technology.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal MeasureTheory NNReal Topology
open MeasureTheory Set Function Metric Module Filter

namespace NLA.TR06.Area.Proposed

def isometricOperators (m N : ℕ) : Set (Euclid m →L[ℝ] Euclid N) :=
  {A | ∀ x, ‖A x‖ = ‖x‖}

/-- The set of orthonormal frames, represented without a chosen basis, is compact.
This also includes the zero-dimensional domain. -/
theorem isCompact_isometricOperators (m N : ℕ) : IsCompact (isometricOperators m N) := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  constructor
  · simp only [isometricOperators, ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
  · apply (Metric.isBounded_iff_subset_closedBall (0 : Euclid m →L[ℝ] Euclid N)).mpr
    refine ⟨1, ?_⟩
    intro A hA
    rw [mem_closedBall_zero_iff]
    apply ContinuousLinearMap.opNorm_le_bound A zero_le_one
    intro x
    simp only [hA x, one_mul, le_refl]

/-- An injective coordinate restriction has a uniform inverse norm bound throughout
an open operator neighborhood. This elementary perturbation bound avoids inversion. -/
theorem exists_coordinate_bound_neighborhood {m N : ℕ}
    (A : Euclid m →L[ℝ] Euclid N) (hA : Injective A) :
    ∃ (σ : Fin m ↪ Fin N) (K : ℝ≥0) (U : Set (Euclid m →L[ℝ] Euclid N)),
      0 < K ∧ IsOpen U ∧ A ∈ U ∧
      ∀ B ∈ U, ∀ x, ‖x‖ ≤ (K : ℝ) * ‖coordProjectionL σ (B x)‖ := by
  obtain ⟨σ, hσ⟩ := exists_injective_coordinate_projection A hA
  obtain ⟨K, hK, hanti⟩ := ((coordProjectionL σ).comp A).injective_iff_antilipschitz.mp hσ
  let δ : ℝ := (2 * (K : ℝ))⁻¹
  have hKr : (0 : ℝ) < K := hK
  have hδ : 0 < δ := by positivity
  have hKδ : (K : ℝ) * δ = 1 / 2 := by
    dsimp [δ]
    field_simp
  let U := {B : Euclid m →L[ℝ] Euclid N |
    ‖(coordProjectionL σ).comp B - (coordProjectionL σ).comp A‖ < δ}
  refine ⟨σ, 2 * K, U, by positivity, ?_, ?_, ?_⟩
  · exact isOpen_lt (by fun_prop) continuous_const
  · simp only [U, mem_ofPred_eq, sub_self, norm_zero]
    exact hδ
  · intro B hB x
    have hbase : ‖x‖ ≤ (K : ℝ) * ‖coordProjectionL σ (A x)‖ :=
      ZeroHomClass.bound_of_antilipschitz ((coordProjectionL σ).comp A) hanti x
    have hdiff : ‖coordProjectionL σ (A x) - coordProjectionL σ (B x)‖ ≤ δ * ‖x‖ := by
      rw [norm_sub_rev]
      exact (((coordProjectionL σ).comp B - (coordProjectionL σ).comp A).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hB.le (norm_nonneg x))
    have htri : ‖coordProjectionL σ (A x)‖ ≤ ‖coordProjectionL σ (B x)‖ + δ * ‖x‖ :=
      (norm_le_norm_add_norm_sub (coordProjectionL σ (B x))
        (coordProjectionL σ (A x))).trans (by
          gcongr
          simpa only [norm_sub_rev] using hdiff)
    have hm := mul_le_mul_of_nonneg_left htri hKr.le
    have hc : (K : ℝ) * (δ * ‖x‖) = (1 / 2 : ℝ) * ‖x‖ := by
      rw [← mul_assoc, hKδ]
    simp only [mul_add, hc] at hm
    change ‖x‖ ≤ (2 * (K : ℝ)) * _
    nlinarith

/-- One finite constant works for a suitable coordinate projection of every
orthonormal m-frame in R^N. No optimal numerical constant is required. -/
theorem uniform_isometric_coordinate_bound (m N : ℕ) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ A ∈ isometricOperators m N,
      ∃ σ : Fin m ↪ Fin N, ∀ x, ‖x‖ ≤ (K : ℝ) * ‖coordProjectionL σ (A x)‖ := by
  classical
  have hinj (A : isometricOperators m N) : Injective A.val := by
    let L : Euclid m →ₗᵢ[ℝ] Euclid N :=
      { A.val.toLinearMap with norm_map' := A.property }
    exact L.injective
  choose σ K U hK hU hmem hbound using
    (fun A : isometricOperators m N => exists_coordinate_bound_neighborhood A.val (hinj A))
  obtain ⟨q, hq⟩ := (isCompact_isometricOperators m N).elim_finite_subcover U hU (by
    intro A hA
    exact mem_iUnion.mpr ⟨⟨A, hA⟩, hmem ⟨A, hA⟩⟩)
  refine ⟨1 + q.sup K, by positivity, ?_⟩
  intro A hA
  obtain ⟨B, hBq, hBU⟩ := mem_iUnion₂.mp (hq hA)
  refine ⟨σ B, fun x => (hbound B A hBU x).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact_mod_cast (Finset.le_sup hBq).trans (le_add_self : q.sup K ≤ 1 + q.sup K)


end NLA.TR06.Area.Proposed

end
end

-- NLA.TR06.ProjectionTangent
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants
Department of Computing and Mathematical Sciences, California Institute of Technology.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal MeasureTheory NNReal Topology
open MeasureTheory Set Function Metric Module Filter

namespace NLA.TR06.Area.Proposed

/-- The frame bound controls the inverse coordinate projection on every tangent
plane, independently of the conditioning of its initial parametrization. -/
theorem uniform_tangent_coordinate_bound (m N : ℕ) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ A : Euclid m →L[ℝ] Euclid N, Injective A →
      ∃ σ : Fin m ↪ Fin N, ∀ x, ‖A x‖ ≤ (K : ℝ) * ‖coordProjectionL σ (A x)‖ := by
  classical
  obtain ⟨K, hK, hbound⟩ := uniform_isometric_coordinate_bound m N
  refine ⟨K, hK, ?_⟩
  intro A hA
  have hdim : Module.finrank ℝ A.toLinearMap.range = m := by
    simpa only [finrank_euclideanSpace_fin] using LinearMap.finrank_range_of_inj hA
  let b : OrthonormalBasis (Fin m) ℝ A.toLinearMap.range :=
    (stdOrthonormalBasis ℝ A.toLinearMap.range).reindex (finCongr hdim)
  let L : Euclid m →ₗᵢ[ℝ] Euclid N :=
    A.toLinearMap.range.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  obtain ⟨σ, hσ⟩ := hbound L.toContinuousLinearMap L.norm_map
  refine ⟨σ, ?_⟩
  intro x
  let v : A.toLinearMap.range := A.rangeRestrict x
  have hLv : L (b.repr v) = A x := by
    change ((b.repr.symm (b.repr v) : A.toLinearMap.range) : Euclid N) = A x
    rw [b.repr.symm_apply_apply]
    rfl
  have H := hσ (b.repr v)
  change ‖b.repr v‖ ≤ (K : ℝ) * ‖coordProjectionL σ (L (b.repr v))‖ at H
  rw [hLv, b.repr.norm_map] at H
  exact H

/-- Package a tangent coordinate projection as a genuine equivalence; its
inverse followed by the original immersion derivative has the uniform norm bound. -/
theorem tangent_coordinate_equiv {m N : ℕ} {K : ℝ≥0}
    (A : Euclid m →L[ℝ] Euclid N) (hA : Injective A)
    (σ : Fin m ↪ Fin N)
    (hbound : ∀ x, ‖A x‖ ≤ (K : ℝ) * ‖coordProjectionL σ (A x)‖) :
    ∃ e : Euclid m ≃L[ℝ] Euclid m,
      (e : Euclid m →L[ℝ] Euclid m) = (coordProjectionL σ).comp A ∧
      ‖A.comp (e.symm : Euclid m →L[ℝ] Euclid m)‖ ≤ K := by
  have hinj : Injective ((coordProjectionL σ).comp A) := by
    intro x y hxy
    have H := hbound (x - y)
    have hz : coordProjectionL σ (A (x - y)) = 0 := by
      simpa only [map_sub, sub_eq_zero, ContinuousLinearMap.comp_apply] using hxy
    rw [hz, norm_zero, mul_zero] at H
    apply hA
    exact sub_eq_zero.mp (by simpa only [map_sub] using norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))
  let e : Euclid m ≃L[ℝ] Euclid m :=
    (LinearEquiv.ofBijective ((coordProjectionL σ).comp A).toLinearMap
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have he : (e : Euclid m →L[ℝ] Euclid m) = (coordProjectionL σ).comp A := rfl
  refine ⟨e, he, ContinuousLinearMap.opNorm_le_bound _ K.2 ?_⟩
  intro x
  have H := hbound (e.symm x)
  have hx : coordProjectionL σ (A (e.symm x)) = x := by
    change ((coordProjectionL σ).comp A) (e.symm x) = x
    rw [← he]
    exact e.apply_symm_apply x
  rw [hx] at H
  exact H


end NLA.TR06.Area.Proposed

end
end

-- NLA.TR06.ProjectionLocal
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants
Department of Computing and Mathematical Sciences, California Institute of Technology.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal MeasureTheory NNReal Topology
open MeasureTheory Set Function Metric Module Filter

namespace NLA.TR06.Area.Proposed

/-- A right-inverse projection chart is locally injective on the entire set S,
since its target is open in S. No restriction to a chosen sheet is substituted. -/
theorem projection_chart_locally_injective {m N : ℕ} {S : Set (Euclid N)}
    (σ : Fin m ↪ Fin N) (b : OpenPartialHomeomorph (Euclid m) S)
    (hπ : ∀ x ∈ b.source, coordProjection σ (b x).val = x) :
    (fun x => (b x).val) '' b.source ⊆ ProjectionLocallyInjectiveSet S σ := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := hz
  have hb : b x ∈ b.target := b.map_source hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp b.open_target (b x) hb
  refine ⟨(b x).property, ε, hε, ?_⟩
  intro y hy w hw heq
  have hyb : (⟨y, hy.1⟩ : S) ∈ b.target := hball hy.2
  have hwb : (⟨w, hw.1⟩ : S) ∈ b.target := hball hw.2
  have hyp : coordProjection σ y = b.symm ⟨y, hy.1⟩ := by
    simpa only [b.right_inv hyb] using hπ (b.symm ⟨y, hy.1⟩) (b.symm.map_source hyb)
  have hwp : coordProjection σ w = b.symm ⟨w, hw.1⟩ := by
    simpa only [b.right_inv hwb] using hπ (b.symm ⟨w, hw.1⟩) (b.symm.map_source hwb)
  have hs : (⟨y, hy.1⟩ : S) = ⟨w, hw.1⟩ :=
    b.symm.injOn hyb hwb (by rwa [← hyp, ← hwp])
  exact congrArg Subtype.val hs

/-- Every smooth embedded chart can locally be replaced by a coordinate-projection
inverse chart with the common dimension-dependent Lipschitz bound. -/
theorem local_projection_charts (m N : ℕ) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ (S : Set (Euclid N)), HasSmoothEmbeddedCharts m S →
      ∀ z : S, ∃ (σ : Fin m ↪ Fin N) (b : OpenPartialHomeomorph (Euclid m) S),
        z ∈ b.target ∧ LipschitzOnWith K (fun x => (b x).val) b.source ∧
        (∀ x ∈ b.source, coordProjection σ (b x).val = x) := by
  classical
  obtain ⟨K, hK, hbound⟩ := uniform_tangent_coordinate_bound m N
  refine ⟨2 * K, by positivity, ?_⟩
  intro S hS z
  obtain ⟨c, hzc, hcsmooth, hcinj⟩ := hS z
  let u := c.symm z
  have hu : u ∈ c.source := c.symm.map_source hzc
  let g : Euclid m → Euclid N := fun v => (c v).val
  let A := fderiv ℝ g u
  have hA : Injective A := hcinj u hu
  have hg : HasStrictFDerivAt g A u :=
    (hcsmooth.contDiffAt (c.open_source.mem_nhds hu)).hasStrictFDerivAt_fderiv one_ne_zero
  obtain ⟨σ, hσ⟩ := hbound A hA
  obtain ⟨e, he, hnorm⟩ := tangent_coordinate_equiv A hA σ hσ
  let q : Euclid m → Euclid m := fun v => coordProjectionL σ (g v)
  have hq : HasStrictFDerivAt q (e : Euclid m →L[ℝ] Euclid m) u := by
    rw [he]
    exact (coordProjectionL σ).hasStrictFDerivAt.comp u hg
  let l := hq.toOpenPartialHomeomorph q
  let b := l.symm.trans c
  let y := q u
  have hul : u ∈ l.source := hq.mem_toOpenPartialHomeomorph_source
  have hyl : y ∈ l.target := l.map_source hul
  have hyu : l.symm y = u := l.left_inv hul
  have hzb : z ∈ b.target := by
    change z ∈ c.target ∩ c.symm ⁻¹' l.source
    exact ⟨hzc, hul⟩
  have hbzy : b.symm z = y := rfl
  have hinv : HasStrictFDerivAt l.symm
      (e.symm : Euclid m →L[ℝ] Euclid m) y := hq.to_localInverse
  have hg' : HasStrictFDerivAt g A (l.symm y) := by rwa [hyu]
  have hb : HasStrictFDerivAt (fun v => (b v).val)
      (A.comp (e.symm : Euclid m →L[ℝ] Euclid m)) y := hg'.comp y hinv
  have hnorm' : ‖A.comp (e.symm : Euclid m →L[ℝ] Euclid m)‖₊ < 2 * K := by
    have H : ‖A.comp (e.symm : Euclid m →L[ℝ] Euclid m)‖₊ ≤ K := hnorm
    exact H.trans_lt (by simpa only [two_mul] using lt_add_of_pos_right K hK)
  obtain ⟨U, hU, hLip⟩ := hb.exists_lipschitzOnWith_of_nnnorm_lt (2 * K) hnorm'
  refine ⟨σ, b.restr U, ?_, ?_, ?_⟩
  · rw [b.restr_target]
    exact ⟨hzb, by rw [mem_preimage, hbzy]; exact mem_interior_iff_mem_nhds.mpr hU⟩
  · exact hLip.mono (fun x hx => interior_subset hx.2)
  · intro x hx
    have hxb : x ∈ b.source := hx.1
    have hxl : x ∈ l.target := hxb.1
    change l (l.symm x) = x
    exact l.right_inv hxl


end NLA.TR06.Area.Proposed

end
end

-- NLA.TR06.ProjectionAtlas
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants
Department of Computing and Mathematical Sciences, California Institute of Technology.

This proves exactly the independently reviewed boundary C. Uniform algebraic
or semialgebraic fiber bounds remain a separate, unproved obligation D.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal MeasureTheory NNReal Topology
open MeasureTheory Set Function Metric Module Filter

namespace NLA.TR06.Area.Proposed

/-- In dimension zero the chart hypothesis really gives a discrete, countable set.
This records the degenerate case explicitly; the atlas construction below also
works uniformly in dimension zero. -/
theorem zero_dimensional_charts_countable {N : ℕ} {S : Set (Euclid N)}
    (hS : HasSmoothEmbeddedCharts 0 S) : S.Countable := by
  have hdiscrete : DiscreteTopology S := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro z
    obtain ⟨c, hz, -, -⟩ := hS z
    have htarget : c.target = {z} := by
      apply subset_antisymm
      · intro w hw
        exact mem_singleton_iff.mpr
          (c.symm.injOn hw hz (Subsingleton.elim _ _))
      · exact singleton_subset_iff.mpr hz
    rw [← htarget]
    exact c.open_target
  let := hdiscrete
  exact Countable.to_set (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)

/-- The uniform coordinate projection atlas, with no finiteness-of-volume or
semialgebraic hypotheses. Empty sets and zero-dimensional charts are included. -/
theorem uniform_projection_atlas : UniformProjectionAtlasStatement := by
  classical
  intro m N S _hm hS
  by_cases hne : S = ∅
  · subst S
    refine ⟨1, fun _ _ => ∅, fun _ _ _ => 0, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun _ _ => MeasurableSet.empty
    · exact fun _ _ x hx => hx.elim
    · simp
    · simp
    · intro a b hab; simp
    · simp
  obtain ⟨K, hK, hlocal⟩ := local_projection_charts m N
  choose σ c hmem hLip hπ using hlocal S hS
  obtain ⟨q, hqcount, hqcover⟩ := isLindelof_univ.elim_countable_subcover
    (fun z : S => (c z).target) (fun z => (c z).open_target) (by
      intro z _
      exact mem_iUnion.mpr ⟨z, hmem z⟩)
  obtain ⟨z0, hz0⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hqne : q.Nonempty := by
    obtain ⟨z, hz, -⟩ := mem_iUnion₂.mp (hqcover (show (⟨z0, hz0⟩ : S) ∈ Set.univ from mem_univ _))
    exact ⟨z, hz⟩
  obtain ⟨e, he⟩ := hqcount.exists_surjective hqne
  let C : ℕ → OpenPartialHomeomorph (Euclid m) S := fun j => c (e j).val
  let p : ℕ → (Fin m ↪ Fin N) := fun j => σ (e j).val
  let g : ℕ → Euclid m → Euclid N := fun j x => (C j x).val
  have hcover : ∀ z : S, ∃ j, z ∈ (C j).target := by
    intro z
    obtain ⟨w, hwq, hw⟩ := mem_iUnion₂.mp (hqcover (mem_univ z))
    obtain ⟨j, hj⟩ := he ⟨w, hwq⟩
    refine ⟨j, ?_⟩
    simpa only [C, hj] using hw
  let W : ℕ → Set (Euclid N) := fun j => g j '' (C j).source
  have hWmeas (j : ℕ) : MeasurableSet (W j) := by
    apply (C j).open_source.measurableSet.image_of_continuousOn_injOn
      (hLip (e j).val).continuousOn
    intro x hx y hy hxy
    exact (C j).injOn hx hy (Subtype.ext hxy)
  have hWcover : S = ⋃ j, W j := by
    apply subset_antisymm
    · intro z hz
      obtain ⟨j, hj⟩ := hcover ⟨z, hz⟩
      exact mem_iUnion.mpr ⟨j, (C j).symm ⟨z, hz⟩,
        (C j).symm.map_source hj, congrArg Subtype.val ((C j).right_inv hj)⟩
    · intro z hz
      obtain ⟨j, x, -, rfl⟩ := mem_iUnion.mp hz
      exact (C j x).property
  let P := disjointed W
  have hPmeas (j : ℕ) : MeasurableSet (P j) := MeasurableSet.disjointed hWmeas j
  have hPsub (j : ℕ) : P j ⊆ W j := disjointed_subset W j
  have hPcover : S = ⋃ j, P j := by rw [iUnion_disjointed]; exact hWcover
  have hπ' (j : ℕ) : ∀ x ∈ (C j).source, coordProjection (p j) (g j x) = x :=
    hπ (e j).val
  have hπinj (j : ℕ) : Set.InjOn (coordProjection (p j)) (W j) := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    have huv : u = v := by rwa [hπ' j u hu, hπ' j v hv] at hxy
    exact congrArg (g j) huv
  let t : ℕ → Set (Euclid m) := fun j => coordProjection (p j) '' P j
  have htmeas (j : ℕ) : MeasurableSet (t j) :=
    (hPmeas j).image_of_continuousOn_injOn (coordProjectionL (p j)).continuous.continuousOn
      ((hπinj j).mono (hPsub j))
  have htsub (j : ℕ) : t j ⊆ (C j).source := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨u, hu, rfl⟩ := hPsub j hy
    rwa [hπ' j u hu]
  have himage (j : ℕ) : g j '' t j = P j := by
    apply subset_antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨u, hu, rfl⟩ := hPsub j hz
      simpa only [hπ' j u hu] using hz
    · intro y hy
      obtain ⟨u, hu, hgu⟩ := hPsub j hy
      refine ⟨u, ⟨y, hy, ?_⟩, hgu⟩
      rw [← hgu, hπ' j u hu]
  have hloc (j : ℕ) : g j '' t j ⊆ ProjectionLocallyInjectiveSet S (p j) :=
    (Set.image_mono (htsub j)).trans
      (projection_chart_locally_injective (p j) (C j) (hπ' j))
  let T : (Fin m ↪ Fin N) → ℕ → Set (Euclid m) :=
    fun σ j => if p j = σ then t j else ∅
  have hgroup (σ : Fin m ↪ Fin N) (j : ℕ) :
      g j '' T σ j = if p j = σ then P j else ∅ := by
    dsimp [T]
    split_ifs <;> simp only [himage, image_empty]
  refine ⟨K, T, fun _ j => g j, hK, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ j
    dsimp [T]
    split_ifs
    · exact htmeas j
    · exact MeasurableSet.empty
  · intro σ j
    apply (hLip (e j).val).mono
    dsimp [T]
    split_ifs
    · exact htsub j
    · exact empty_subset _
  · intro σ j x hx
    dsimp [T] at hx
    split_ifs at hx with h
    · subst σ
      exact hπ' j x (htsub j hx)
    · exact hx.elim
  · intro σ j
    dsimp [T]
    split_ifs with h
    · subst σ
      exact hloc j
    · simp
  · intro a b hab
    change Disjoint (g a.2 '' T a.1 a.2) (g b.2 '' T b.1 b.2)
    rw [hgroup, hgroup]
    split_ifs with ha hb
    · apply disjoint_disjointed W
      intro hj
      apply hab
      apply Prod.ext
      · rw [hj] at ha
        exact ha.symm.trans hb
      · exact hj
    · simp
    · simp
    · simp
  · rw [hPcover]
    ext y
    simp only [mem_iUnion, hgroup]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨p j, j, by simpa using hj⟩
    · rintro ⟨σ, j, hj⟩
      split_ifs at hj with h
      · exact ⟨j, hj⟩
      · exact hj.elim


end NLA.TR06.Area.Proposed

end
end

