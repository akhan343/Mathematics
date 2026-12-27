module
public import RA18.Ellipsoid
@[expose] public section
/-! A duplicated simplex at the exact threshold for (8,3). -/
open Matrix Finset
noncomputable section
namespace RA18

def tag8 : Fin 8 → Fin 4 := ![0,1,2,3,0,1,2,3]
def four : Fin 4 → V3 := ![![1,0,0],![0,1,0],![0,0,1],![1,1,1]]
def probe : Fin 4 → V3 := ![![-3,1,1],![1,-3,1],![1,1,-3],![1,1,1]]
def simplex : Frame (Fin 8) 3 := Matrix.of fun i => four (tag8 i)

lemma simplex_full : full simplex := by
  intro x y h
  ext i
  fin_cases i
  · simpa [simplex,tag8,four,mulVec,dotProduct,Fin.sum_univ_succ] using congrFun h 0
  · simpa [simplex,tag8,four,mulVec,dotProduct,Fin.sum_univ_succ] using congrFun h 1
  · simpa [simplex,tag8,four,mulVec,dotProduct,Fin.sum_univ_succ] using congrFun h 2

lemma one_probe (i j : Fin 4) (h : i ≠ j) : (four i ⬝ᵥ probe j)^2 = 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [four,probe,dotProduct,Fin.sum_univ_succ] at *

lemma probe_total (j : Fin 4) :
    (simplex *ᵥ probe j) ⬝ᵥ (simplex *ᵥ probe j) = 24 := by
  fin_cases j <;> norm_num [simplex,four,tag8,probe,mulVec,dotProduct,Fin.sum_univ_succ]

lemma choices (e : Fin 3 ↪ Fin 8) :
    ∃ j, (rows simplex e *ᵥ probe j) ⬝ᵥ (rows simplex e *ᵥ probe j) = 3 := by
  have hn : ¬Function.Surjective (tag8 ∘ e) := by
    intro h
    have hc := Fintype.card_le_of_surjective _ h
    simp at hc
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  refine ⟨j,?_⟩
  have he (i) : ((rows simplex e *ᵥ probe j) i)^2 = 1 :=
    one_probe (tag8 (e i)) j (hj i)
  unfold dotProduct
  simp_rw [← sq,he]
  norm_num

theorem sharp83 :
    let U := normalizeFrame simplex
    ortho U ∧ (∃ e, inverseBound 8 (rows U e)) ∧
    ∀ e, ∃ x, x ⬝ᵥ x = 24 ∧ (rows U e *ᵥ x) ⬝ᵥ (rows U e *ᵥ x) = 3 := by
  have ho := normalized simplex_full
  refine ⟨ho,?_,fun e => ?_⟩
  · let z : V6 := ![1,1,1,-2,0,0]
    have hz : design simplex *ᵥ z = 1 := by
      ext i
      fin_cases i <;> norm_num [design,simplex,mono3,tag8,four,z,mulVec,dotProduct,Fin.sum_univ_succ]
    have hn : ¬positiveQuad z := by
      intro h
      specialize h ![1,1,0] (by intro he; simpa using congrFun he 0)
      norm_num [mono3,z,dotProduct,Fin.sum_univ_succ] at h
    have hh := uniform_capture simplex (nonelliptic simplex _ (fun _ => by positivity)
      (by norm_num) z hz hn)
    obtain ⟨s,hs,h⟩ := hh
    obtain ⟨t,hst,_,ht⟩ := exists_subsuperset_card_eq (subset_univ s) hs
      (show 3 ≤ (univ : Finset (Fin 8)).card by simp)
    let a := (equivFinOfCardEq ht).symm
    let e : Fin 3 ↪ Fin 8 := ⟨fun i => (a i).val,Subtype.val_injective.comp a.injective⟩
    have hd : dominates simplex e := by
      intro x
      have hl := (h x).trans (sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ => sq_nonneg _))
      rw [← all_count _ _ _ (e := a)] at hl
      have hp : 0 < (Fintype.card (Fin 8):ℝ) := by norm_num
      rw [inv_mul_le_iff₀ hp] at hl
      simp only [signals,sq] at hl
      exact hl
    have hy := (normalize_iff simplex_full e).mpr ((psd_iff _ e).mpr hd)
    exact ⟨e, floor_iff_inverse.mp (by simpa using hy)⟩
  · obtain ⟨j,hj⟩ := choices e
    have he : (normalizeFrame simplex) * root simplex = simplex := by
      rw [normalizeFrame,Matrix.mul_assoc,nonsing_inv_mul _ (root_unit simplex_full),Matrix.mul_one]
    refine ⟨root simplex *ᵥ probe j,?_,?_⟩
    · rw [← norm_eq ho,mulVec_mulVec,he,probe_total]
    · have hh : rows (normalizeFrame simplex) e * root simplex = rows simplex e := by
        exact (submatrix_mul (normalizeFrame simplex) (root simplex) e id id
          Function.bijective_id).symm.trans (congrArg (fun M => rows M e) he)
      rw [mulVec_mulVec,hh,hj]

end RA18
