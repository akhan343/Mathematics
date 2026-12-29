module
public import FR11.Balanced

/-! # Openness of recovery on the whole signal space -/

@[expose] public section
noncomputable section
open Matrix Set Metric
namespace FR11.Integral

variable {𝕜 : Type*} [RCLike 𝕜] {d m : ℕ}

abbrev UnitVec (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) := ↥(sphere (0 : Fin d → 𝕜) 1)

theorem unit_ne_zero (v : UnitVec 𝕜 d) : v.val ≠ 0 := by
  intro hz
  have h := v.property
  simp [hz] at h

def obstruction (A : Family 𝕜 d m) (x y : Fin d → 𝕜) : Prop :=
  Balanced x y ∧ ∀ j, star x ⬝ᵥ (A j *ᵥ y) + star y ⬝ᵥ (A j *ᵥ x) = 0

theorem scaled {A : Family 𝕜 d m} {x y : Fin d → 𝕜} (h : obstruction A x y) (u v : ℝ) :
    obstruction A (u • x) (v • y) := by
  obtain ⟨hb,h⟩ := h
  unfold Balanced at hb
  constructor
  · simp only [Balanced,star_smul,star_trivial,smul_dotProduct,dotProduct_smul,hb]
    rw [smul_comm]
  intro j
  simp only [star_smul,star_trivial,mulVec_smul,smul_dotProduct,dotProduct_smul]
  rw [smul_comm v u,← smul_add,← smul_add,h,smul_zero,smul_zero]

theorem fails_iff (A : Family 𝕜 d m) :
    ¬Retrieves A ↔ ∃ z : UnitVec 𝕜 d × UnitVec 𝕜 d, obstruction A z.1 z.2 := by
  constructor
  · intro hn
    rw [test] at hn
    push Not at hn
    obtain ⟨x,y,hb,he,hx,hy⟩ := hn
    have un (x : Fin d → 𝕜) (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0 : Fin d → 𝕜) 1 := by
      simpa using (norm_smul_inv_norm (𝕜 := ℝ) hx)
    exact ⟨(⟨_,un x hx⟩,⟨_,un y hy⟩),scaled ⟨hb,he⟩ _ _⟩
  · rintro ⟨⟨x,y⟩,hb,he⟩ hr
    exact ((test A).mp hr _ _ hb he).elim (unit_ne_zero x) (unit_ne_zero y)

theorem isOpen_retrieves : IsOpen {A : Family 𝕜 d m | Retrieves A} := by
  let : CompactSpace (UnitVec 𝕜 d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let T := Family 𝕜 d m × UnitVec 𝕜 d × UnitVec 𝕜 d
  let P : Set T := {t | obstruction t.1 t.2.1.val t.2.2.val}
  have hx : Continuous (fun t : T => t.2.1.val) := continuous_snd.fst.subtypeVal
  have hy : Continuous (fun t : T => t.2.2.val) := continuous_snd.snd.subtypeVal
  have hs : IsClosed P := by
    unfold P obstruction Balanced
    simp only [ofPred_and,ofPred_forall]
    refine (isClosed_eq (hx.star.dotProduct hy) (hy.star.dotProduct hx)).inter
      (isClosed_iInter fun j => ?_)
    have ha : Continuous (fun t : T => t.1 j) := (continuous_apply j).comp continuous_fst
    exact isClosed_eq ((hx.star.dotProduct (ha.matrix_mulVec hy)).add
      (hy.star.dotProduct (ha.matrix_mulVec hx))) continuous_const
  rw [← isClosed_compl_iff]
  have aux : {A : Family 𝕜 d m | Retrieves A}ᶜ = Prod.fst '' P := by
    ext A
    change ¬Retrieves A ↔ _
    rw [fails_iff]
    exact ⟨fun ⟨z,h⟩ => ⟨(A,z),h,rfl⟩, fun ⟨⟨_,z⟩,h,rfl⟩ => ⟨z,h⟩⟩
  rw [aux]
  exact isClosedMap_fst_of_compactSpace _ hs

#print axioms test
#print axioms isOpen_retrieves

end FR11.Integral
