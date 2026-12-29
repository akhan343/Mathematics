module
public import FR11.Integral
public import FR11.HopfPositive

/-! # Integral positive definite witnesses -/

@[expose] public section
noncomputable section
open Matrix Set Metric Filter Topology
namespace FR11.Integral

variable {d m : ℕ}

theorem open_positive (j : Fin m) : IsOpen {A : Family ℝ d m |
    ∀ x : UnitVec ℝ d, 0 < quad A x.val j} := by
  let T := Family ℝ d m × UnitVec ℝ d
  let : CompactSpace (UnitVec ℝ d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let P : Set T := {t | quad t.1 t.2.val j ≤ 0}
  have hs : IsClosed P := by
    have hx : Continuous (fun t : T => t.2.val) := continuous_snd.subtypeVal
    have ha : Continuous (fun t : T => t.1 j) := (continuous_apply j).comp continuous_fst
    exact isClosed_le (hx.star.dotProduct (ha.matrix_mulVec hx)) continuous_const
  rw [← isClosed_compl_iff]
  have aux : {A : Family ℝ d m | ∀ x : UnitVec ℝ d, 0 < quad A x.val j}ᶜ =
      Prod.fst '' P := by
    ext A
    change (¬∀ x : UnitVec ℝ d, 0 < quad A x.val j) ↔ _
    simp only [not_forall,not_lt]
    exact ⟨fun ⟨x,h⟩ => ⟨(A,x),h,rfl⟩,fun ⟨⟨_,x⟩,h,rfl⟩ => ⟨x,h⟩⟩
  rw [aux]
  exact isClosedMap_fst_of_compactSpace _ hs

theorem positive {A : Family ℝ d m} (ha : ∀ j, (A j).PosDef) :
    ∀ᶠ n : ℕ in atTop, ∀ j, (quantize A n j).PosDef := by
  rw [eventually_all]
  intro j
  have hi : A ∈ {B : Family ℝ d m | ∀ x : UnitVec ℝ d, 0 < quad B x.val j} :=
    fun x => (ha j).dotProduct_mulVec_pos (unit_ne_zero x)
  filter_upwards [(converge A).eventually ((open_positive j).eventually_mem hi),
    eventually_gt_atTop 0] with n hn hn'
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (hermitian (fun k => (ha k).isHermitian) n j)
  intro x hx
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
    simpa using (norm_smul_inv_norm (𝕜 := ℝ) hx)
  have ht := hn (⟨_,hu⟩ : UnitVec ℝ d)
  simp only [quad,Pi.smul_apply,star_trivial,smul_mulVec,mulVec_smul,
    dotProduct_smul,smul_dotProduct,smul_eq_mul] at ht
  rw [star_trivial]
  have hp : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)
  have hp' : 0 < (n : ℝ)⁻¹ := by positivity
  by_contra! he
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hp.le
    (mul_nonpos_of_nonneg_of_nonpos hp'.le (mul_nonpos_of_nonneg_of_nonpos hp.le he)))) ht

def IntegralPD (d m : ℕ) : Prop :=
  ∃ A : Family ℝ d m, (∀ j i k, ∃ a : ℤ, A j i k = a) ∧
    (∀ j, (A j).PosDef) ∧ Retrieves A

theorem integralPD (h : ∃ A : Family ℝ d m, (∀ j, (A j).PosDef) ∧ Retrieves A) :
    IntegralPD d m := by
  obtain ⟨A,ha,hr⟩ := h
  obtain ⟨n,Hn,hn⟩ := ((positive ha).and (retrieves hr)).exists
  refine ⟨_,?_,Hn,hn⟩
  intro j i k
  obtain ⟨a,b,he⟩ := integral A n j i k
  exact ⟨a,by simpa using he⟩

theorem integers (n : ℕ) (hn : 2 ≤ n) :
    IntegralPD (4*n) (8*n-4) ∧ IntegralPD (4*n-1) (8*n-4) :=
  ⟨integralPD (Hopf.Generic.positive n hn),integralPD (Hopf.Generic.positive_prev n hn)⟩

#print axioms positive
#print axioms integers

end FR11.Integral
