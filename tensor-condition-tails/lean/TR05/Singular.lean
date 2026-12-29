import TR05.Condition
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-! Coordinate-free Terracini operator on the subspace of packed tangent tuples.
It takes the true induced subspace metric on its domain. -/
noncomputable section
set_option autoImplicit false
open scoped ENNReal
open NLA.Statements.TR06 NLA.Proofs.TR06 Module
namespace TR05

section
variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- Change from arbitrary parameters to the differential on the product
tangent subspace equipped with its ambient norm. -/
def onTangent (P : E →L[ℝ] F) (A : E →L[ℝ] G) (hP : Function.Injective P) :
    LinearMap.range P.toLinearMap →L[ℝ] G :=
  A.comp (LinearEquiv.ofInjective P.toLinearMap hP).toContinuousLinearEquiv.symm.toContinuousLinearMap

theorem jacobian_eq (T : E →L[ℝ] F) :
    T.toLinearMap.normDet = Real.sqrt (T.adjoint.comp T).det ∧
    T.toLinearMap.normDet = ∏ i ∈ Finset.range (finrank ℝ E), T.toLinearMap.singularValues i :=
  ⟨by rw [← T.normDet_sq]; exact (Real.sqrt_sq T.toLinearMap.normDet_nonneg).symm,
   T.toLinearMap.normDet_eq_prod_singularValues⟩

theorem ratio_eq_reciprocal (P : E →L[ℝ] F) (A : E →L[ℝ] G)
    (hP : Function.Injective P) (hA : Function.Injective A) (h : 0 < finrank ℝ E) :
    (⨆ v, ENNReal.ofReal (‖P v‖ / ‖A v‖)) =
    ENNReal.ofReal (1 / (onTangent P A hP).toLinearMap.singularValues (finrank ℝ E - 1)) := by
  let e := LinearEquiv.ofInjective P.toLinearMap hP
  let T := (onTangent P A hP).toLinearMap
  let k := finrank ℝ E - 1
  have hT (x : E) : T (e x) = A x := by simp [T,onTangent,e]
  have hnorm (x : E) : ‖e x‖ = ‖P x‖ := rfl
  have hd : finrank ℝ (LinearMap.range P.toLinearMap) = finrank ℝ E := e.finrank_eq.symm
  let last : Fin (finrank ℝ (LinearMap.range P.toLinearMap)) :=
    ⟨k,by rw [hd]; unfold k; omega⟩
  obtain ⟨w,hw⟩ := e.surjective (T.rightSingularBasis last)
  have hw1 : ‖P w‖ = 1 := by rw [← hnorm,hw,OrthonormalBasis.norm_eq_one]
  have hw2 : ‖A w‖ = T.singularValues k := by
    rw [← hT, hw]
    exact T.norm_apply_rightSingularBasis last
  have hs : 0 < T.singularValues k := by
    rw [← hw2,norm_pos_iff]
    intro hz
    have hw0 := hA (hz.trans (map_zero _).symm)
    simp [hw0] at hw1
  apply le_antisymm
  · apply iSup_le
    intro v
    apply ENNReal.ofReal_le_ofReal
    change ‖P v‖ / ‖A v‖ ≤ 1 / T.singularValues k
    by_cases hv : A v = 0
    · rw [hv,norm_zero,div_zero]; positivity
    rw [div_le_div_iff₀ (norm_pos_iff.mpr hv) hs, one_mul, mul_comm, ← hnorm, ← hT]
    apply T.singularValues_mul_norm_le_norm_apply
    apply T.rightSingularBasis.mem_spanIndices_iff.mpr
    intro i hi
    exact (hi (show i.val ≤ k by unfold k; omega)).elim
  · refine le_trans (le_of_eq ?_) (le_iSup (fun v => ENNReal.ofReal (‖P v‖ / ‖A v‖)) w)
    rw [hw1,hw2]
end

section
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
variable (c : NLA.TR06.SmoothDecompositionChart d n r)
    (u : EuclideanSpace ℝ (Fin (NLA.TR06.expectedDimension d n r)))
    (hu : u ∈ c.chart.source)

abbrev tupleD := fderiv ℝ (fun z => pack (c.summands z)) u
abbrev inputD := fderiv ℝ (fun z => (c.chart z).val) u

include hu in
theorem tupleD_injective : Function.Injective (tupleD c u) := by
  intro x y h
  apply c.input_injective_derivative u hu
  unfold tupleD at h
  rw [pack_derivative c u hu, pack_derivative c u hu] at h
  rw [Model.chart_input_derivative_sum c u x hu, Model.chart_input_derivative_sum c u y hu]
  apply Finset.sum_congr rfl
  intro i _
  ext q
  exact congrArg (fun z : EuclideanSpace ℝ (Fin r × Entry n) => z (i,q)) h

def terracini (hu : u ∈ c.chart.source) := onTangent (tupleD c u) (inputD c u)
  (tupleD_injective c u hu)

include hu in
/-- This operator's entire domain consists precisely of the packed rank-one
tangent variations. Its action on every such tuple is summation. -/
theorem terracini_action (j₀ : Fin d) (v : Fin r → Tensor n ℝ) :
    (∀ i, RankOneTangent (c.summands u i) (v i)) ↔
    ∃ h : pack v ∈ LinearMap.range (tupleD c u).toLinearMap,
      terracini c u hu ⟨pack v,h⟩ = ∑ i, v i := by
  rw [Model.chart_tangent_range c j₀ u hu v]
  constructor
  · rintro ⟨w,hw⟩
    have he : tupleD c u w = pack v := by
      unfold tupleD
      rw [pack_derivative c u hu]
      simp_rw [hw]
    refine ⟨⟨w,he⟩,?_⟩
    let e := LinearEquiv.ofInjective (tupleD c u).toLinearMap (tupleD_injective c u hu)
    have hx : (⟨pack v,⟨w,he⟩⟩ : LinearMap.range (tupleD c u).toLinearMap) = e w :=
      Subtype.ext he.symm
    rw [hx]
    have hw' : terracini c u hu (e w) = inputD c u w := by
      simp [terracini,onTangent,e]
    rw [hw']
    unfold inputD
    rw [Model.chart_input_derivative_sum c u w hu]
    simp_rw [hw]
  · rintro ⟨⟨w,hw⟩,_⟩
    change tupleD c u w = pack v at hw
    unfold tupleD at hw
    rw [pack_derivative c u hu] at hw
    refine ⟨w,fun i => ?_⟩
    ext q
    exact congrArg (fun z : EuclideanSpace ℝ (Fin r × Entry n) => z (i,q)) hw

include hu in
theorem condition_eq_reciprocal (j₀ : Fin d) (hr : 0 < r) :
    condition r (c.chart u).val =
      ENNReal.ofReal (1 / (terracini c u hu).toLinearMap.singularValues
        (ManifoldDimension n r - 1)) := by
  rw [condition_eq_branch_norm c j₀ u hu,← NLA.TR06.derivativeRatio_eq_operatorNorm]
  have hh : 0 < NLA.TR06.expectedDimension d n r := by
    unfold NLA.TR06.expectedDimension
    positivity
  have he := ratio_eq_reciprocal (tupleD c u) (inputD c u) (tupleD_injective c u hu)
    (c.input_injective_derivative u hu) (by simpa)
  rw [finrank_euclideanSpace_fin] at he
  exact he

end
end TR05
