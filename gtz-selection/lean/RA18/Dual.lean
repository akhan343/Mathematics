module
public import RA18.Plane
public import RA18.Spectral
@[expose] public section
/-! Selection in corank two, with no nondegeneracy needed on the original data. -/
open Finset Matrix Module
noncomputable section
namespace RA18
variable {ι : Type} [Fintype ι] {r k : ℕ}

def Weighted (A : Frame ι r) (w : ι → ℝ) : Prop :=
  ∃ s : Finset ι, s.card ≤ r ∧ ∀ x, ∑ i, w i * ((A *ᵥ x) i)^2 ≤ ∑ i ∈ s, ((A *ᵥ x) i)^2

lemma kernel_frame (A : Frame ι r) (h : r+k ≤ Fintype.card ι) :
    ∃ C : Frame ι k, full C ∧ Aᵀ * C = 0 := by
  let L := Aᵀ.mulVecLin
  have hr := L.finrank_range_add_finrank_ker
  have hu := Submodule.finrank_le L.range
  simp only [finrank_pi,Fintype.card_fin] at hr hu
  have hk : k ≤ finrank ℝ L.ker := by omega
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank hk
  let C : Frame ι k := Matrix.of fun i j => (f j).val i
  refine ⟨C,mulVec_injective_iff.mpr (hf.map' L.ker.subtype
    (LinearMap.ker_eq_bot.mpr L.ker.injective_subtype)),?_⟩
  ext i j
  exact congrFun (show L (f j).val = 0 from (f j).property) i

lemma dual_estimate [DecidableEq ι] (s : Finset ι) {w x y : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hl : ∀ i, w i < 1)
    (h : ∑ i, w i * ((w i * (1-w i))⁻¹ * (y i)^2) ≤
      ∑ i ∈ s, (w i * (1-w i))⁻¹ * (y i)^2)
    (he : ∀ i ∈ s, y i = w i * x i) (ho : y ⬝ᵥ x = 0) :
    ∑ i, w i * (x i)^2 ≤ ∑ i ∈ sᶜ, (x i)^2 := by
  have eq (i) : w i * ((w i * (1-w i))⁻¹ * (y i)^2) = (y i)^2 / (1-w i) := by
    have hi := (hw i).ne'
    have hn := (sub_pos.mpr (hl i)).ne'
    field_simp
  simp_rw [eq] at h
  rw [← sum_compl_add_sum s] at h
  have hc : ∑ i ∈ sᶜ, (y i)^2/(1-w i) ≤ ∑ i ∈ s, w i * (x i)^2 := by
    apply (le_sub_iff_add_le.mpr h).trans_eq
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hp := (hw i).ne'
    have hn := (sub_pos.mpr (hl i)).ne'
    rw [he i hi]
    field_simp
  unfold dotProduct at ho
  rw [← sum_compl_add_sum s] at ho
  have eq2 : ∑ i ∈ s, y i * x i = ∑ i ∈ s, w i * (x i)^2 := by
    exact sum_congr rfl (fun i hi => by rw [he i hi]; ring)
  rw [eq2] at ho
  have hlower : (∑ i ∈ sᶜ, -(2:ℝ) * (y i * x i)) ≤
      ∑ i ∈ sᶜ, ((x i)^2 - w i * (x i)^2 + (y i)^2/(1-w i)) := by
    refine sum_le_sum fun i _ => ?_
    have hp := sub_pos.mpr (hl i)
    apply sub_le_iff_le_add'.mp
    rw [le_div_iff₀ hp]
    nlinarith [sq_nonneg ((1-w i)*x i+y i)]
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib] at hlower
  rw [← sum_compl_add_sum s]
  linarith

/-- Complementary rows for one prescribed weight vector. -/
def rescale (C : Frame ι k) (w : ι → ℝ) : Frame ι k :=
  Matrix.of fun i j => Real.sqrt ((w i * (1-w i))⁻¹) * C i j

omit [Fintype ι] in
lemma rescale_sq (C : Frame ι k) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hl : ∀ i, w i < 1) (x : Fin k → ℝ) (i : ι) :
    ((rescale C w *ᵥ x) i)^2 = (w i * (1-w i))⁻¹ * ((C *ᵥ x) i)^2 := by
  have hp := inv_pos.mpr (mul_pos (hw i) (sub_pos.mpr (hl i)))
  simp only [rescale,mulVec,dotProduct,of_apply,mul_assoc,← mul_sum,mul_pow,
    Real.sq_sqrt hp.le]

theorem complement_at (A : Frame ι r) (C : Frame ι k)
    (hsize : Fintype.card ι = r+k) (hf : full C) (ho : Aᵀ * C = 0)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hl : ∀ i, w i < 1)
    (hg : Weighted (rescale C w) w) :
    Weighted A w := by
  classical
  let c := fun i => (w i * (1-w i))⁻¹
  have hc (i) : 0 < c i := inv_pos.mpr (mul_pos (hw i) (sub_pos.mpr (hl i)))
  obtain ⟨u,hu,h⟩ := hg
  simp only [rescale_sq C w hw hl] at h
  obtain ⟨s,hus,_,hk⟩ := exists_subsuperset_card_eq (subset_univ u) hu
    (show k ≤ (univ : Finset ι).card by rw [card_univ,hsize]; omega)
  have hh (z) : ∑ i, w i * (c i * ((C *ᵥ z) i)^2) ≤ ∑ i ∈ s, c i * ((C *ᵥ z) i)^2 :=
    (h z).trans (sum_le_sum_of_subset_of_nonneg hus
      fun i _ _ => mul_nonneg (hc _).le (sq_nonneg _))
  let M := C.submatrix (fun i : s => i.val) id
  have inj : Function.Injective M.mulVecLin := by
    intro x y hxy
    have hx : ∀ i ∈ s, (C *ᵥ (x-y)) i = 0 := by
      intro i hi
      rw [mulVec_sub,Pi.sub_apply,sub_eq_zero]
      exact congrFun hxy ⟨i,hi⟩
    have hzero := hh (x-y)
    rw [sum_eq_zero (s := s) (fun i hi => by rw [hx i hi]; simp)] at hzero
    have hn (i) (_ : i ∈ univ) : 0 ≤ w i * (c i * ((C *ᵥ (x-y)) i)^2) :=
      mul_nonneg (hw _).le (mul_nonneg (hc _).le (sq_nonneg _))
    have h0 := (sum_eq_zero_iff_of_nonneg hn).mp (le_antisymm hzero (sum_nonneg hn))
    apply sub_eq_zero.mp
    apply hf
    rw [mulVec_zero]
    ext i
    simpa [(hw i).ne',(hc i).ne'] using h0 i (mem_univ i)
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := M.mulVecLin) (by simp [hk])).mp inj
  refine ⟨sᶜ, by rw [card_compl,hk,hsize]; omega,fun x => ?_⟩
  obtain ⟨z,hz⟩ := surj (fun i : s => w i * (A *ᵥ x) i)
  apply dual_estimate s hw hl (hh z) (fun i hi => congrFun hz ⟨i,hi⟩)
  rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,ho,zero_mulVec,zero_dotProduct]

theorem complement (A : Frame ι r) (C : Frame ι k)
    (hsize : Fintype.card ι = r+k) (hf : full C) (ho : Aᵀ * C = 0)
    (hg : Good (fun i x => (C *ᵥ x) i) k)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hl : ∀ i, w i < 1) (hs : ∑ i, w i ≤ 1) :
    Weighted A w := by
  apply complement_at A C hsize hf ho w hw hl
  let c := fun i => (w i * (1-w i))⁻¹
  have hc (i) : 0 < c i := inv_pos.mpr (mul_pos (hw _) (sub_pos.mpr (hl _)))
  obtain ⟨u,hu,h⟩ := hg w c (fun i => (hw i).le) hs (fun i => (hc i).le)
  refine ⟨u,hu,fun x => ?_⟩
  simp only [rescale_sq C w hw hl]
  exact h x

theorem corank_two (A : Frame ι r) (hsize : Fintype.card ι = r+2)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hl : ∀ i, w i < 1) (hs : ∑ i, w i ≤ 1) :
    Weighted A w := by
  obtain ⟨C,hf,ho⟩ := kernel_frame A hsize.ge
  apply complement A C hsize hf ho _ w hw hl hs
  apply plane _ (fun x => x 0) (fun x => x 1) (fun i => C i 0) (fun i => C i 1)
  intro i x
  simp [mulVec,dotProduct,Fin.sum_univ_succ]


/-- A selection for a target covariance supported on a specified subset. -/
def On (A : Frame ι r) (s : Finset ι) (w : ι → ℝ) : Prop :=
  ∃ t : Finset ι, t.card ≤ r ∧ ∀ x,
    ∑ i ∈ s, w i * ((A *ᵥ x) i)^2 ≤ ∑ i ∈ t, ((A *ᵥ x) i)^2

omit [Fintype ι] in
lemma On.extend {A : Frame ι r} {s : Finset ι} {w : ι → ℝ}
    (h : Weighted (A.submatrix (fun i : s => i.val) id) (fun i => w i.val)) :
    On A s w := by
  obtain ⟨u,hu,h⟩ := h
  refine ⟨u.map (Function.Embedding.subtype (· ∈ s)),by simpa,fun x => ?_⟩
  rw [sum_map,← s.sum_coe_sort (fun i => w i * ((A *ᵥ x) i)^2)]
  exact h x

omit [Fintype ι] in
lemma short (A : Frame ι r) (s : Finset ι) (hsize : s.card ≤ r+1) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i ≤ 1) : On A s w := by
  classical
  by_cases h : s.card ≤ r
  · exact ⟨s,h,fun x => all_rows s w hw hs _⟩
  obtain ⟨f,hf,hne⟩ := relation s (fun i => A i) (by omega)
  obtain ⟨i,hi,hq⟩ := omitRow s w f hw hs hne
  refine ⟨s.erase i,by have := card_erase_lt_of_mem hi; omega,fun x => hq _ ?_⟩
  change ∑ j ∈ s, f j * (∑ k, A j k * x k) = 0
  rw [moment s f (fun i => A i)]
  simp [hf]

omit [Fintype ι] in
theorem small (A : Frame ι r) (s : Finset ι) (hsize : s.card ≤ r+2) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i ≤ 1) : On A s w := by
  classical
  by_cases h : s.card ≤ r+1
  · exact short A s h w hw hs
  by_cases h0 : ∃ i ∈ s, w i = 0
  · obtain ⟨i,hi,he⟩ := h0
    have hh : ∑ j ∈ s.erase i, w j ≤ 1 := by rw [sum_erase_eq_sub hi,he,sub_zero]; exact hs
    obtain ⟨t,ht,hx⟩ := short A (s.erase i) (by have := card_erase_lt_of_mem hi; omega)
      w (fun j hj => hw _ (mem_erase.mp hj).2) hh
    exact ⟨t,ht,fun x => by simpa [sum_erase_eq_sub hi,he] using hx x⟩
  push Not at h0
  have hp (j) (hj : j ∈ s) := lt_of_le_of_ne (hw j hj) (h0 j hj).symm
  have hl (i) (hi : i ∈ s) : w i < 1 := by
    have hn : (s.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi]; omega)
    have hh := sum_pos (fun j hj => hp _ (mem_erase.mp hj).2) hn
    rw [sum_erase_eq_sub hi] at hh
    linarith
  apply On.extend
  exact corank_two _ (by rw [Fintype.card_coe]; omega) _ (fun i => hp _ i.property)
    (fun i => hl _ i.property) (by rw [sum_coe_sort]; exact hs)

end RA18
