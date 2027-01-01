module

public import MF31.Form

/-!
# Combining negatively paired entries

Group indices by the fibres of an endomap. Among groupings having
nonpositive diagonal choose one with least sum of diagonal entries.
Combining two distinct groups with a negative mutual pairing would
strictly lower this sum. Every subset of labels pulls back to a subset
of original indices, even in the presence of unused labels.
-/

@[expose] public section
namespace MF31.Arc
noncomputable section
namespace Merging

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def group {E : Type} [AddCommMonoid E] (f : ι → ι) (u : ι → E) (i : ι) :=
  ∑ k with f k = i, u k

private theorem grouped {E : Type} [AddCommMonoid E] (f : ι → ι) (u : ι → E)
    (s : Finset ι) : ∑ i ∈ s, group f u i = ∑ k with f k ∈ s, u k :=
  Finset.sum_fiberwise_eq_sum_filter Finset.univ s f u

omit [Fintype ι] [DecidableEq ι] in
private theorem total (u w : ι → ℂ) (s : Finset ι) :
    ∑ i ∈ s, ∑ j ∈ s, gram u w i j =
      dot (∑ i ∈ s, u i) (∑ i ∈ s, u i) - dot (∑ i ∈ s, w i) (∑ i ∈ s, w i) := by
  simp only [gram, dot, Complex.re_sum, Complex.im_sum, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 2 <;> exact Finset.sum_comm

private theorem grouped_gram (f : ι → ι) (u w : ι → ℂ) (s : Finset ι) :
    ∑ i ∈ s, ∑ j ∈ s, gram (group f u) (group f w) i j =
      ∑ i with f i ∈ s, ∑ j with f j ∈ s, gram u w i j := by
  rw [total, total, grouped, grouped]

private def join (f : ι → ι) (i j k : ι) := if f k = j then i else f k

private theorem group_join (f : ι → ι) (i j : ι) (hne : i ≠ j) (u : ι → ℂ) (r : ι) :
    group (join f i j) u r =
      if r = i then group f u i + group f u j else
      if r = j then 0 else group f u r := by
  simp only [group, Finset.sum_filter, ← Finset.sum_add_distrib]
  by_cases ri : r = i
  · subst r
    rw [ite_eq_left rfl]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : f k = j <;> simp [join, h, hne.symm]
  rw [ite_eq_right ri]
  by_cases rj : r = j
  · subst r
    rw [ite_eq_left rfl]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h : f k = j <;> simp [join, h, hne]
  rw [ite_eq_right rj]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : f k = j <;> simp [join, h, Ne.symm ri, Ne.symm rj]

private def diagonal (u w : ι → ℂ) (f : ι → ι) (r : ι) :=
  gram (group f u) (group f w) r r

private theorem diagonal_join (u w : ι → ℂ) (f : ι → ι) (i j : ι) (hne : i ≠ j)
    (r : ι) :
    diagonal u w (join f i j) r =
      if r = i then diagonal u w f i + diagonal u w f j +
        2 * gram (group f u) (group f w) i j else
      if r = j then 0 else diagonal u w f r := by
  unfold diagonal gram
  rw [group_join f i j hne, group_join f i j hne]
  by_cases ri : r = i
  · simp only [ite_eq_left ri, dot, Complex.add_re, Complex.add_im]
    ring
  by_cases rj : r = j <;> simp [ri, rj, hne.symm, dot]

private theorem optimal (u w : ι → ℂ) (hz : ∀ i, gram u w i i = 0) :
    ∃ f : ι → ι, (∀ i, diagonal u w f i ≤ 0) ∧
      ∀ i j, i ≠ j → 0 ≤ gram (group f u) (group f w) i j := by
  classical
  let good := Finset.univ.filter fun f : ι → ι => ∀ i, diagonal u w f i ≤ 0
  have hgood : id ∈ good := by
    have ug : group id u = u := by funext i; simp [group, Finset.sum_filter]
    have wg : group id w = w := by funext i; simp [group, Finset.sum_filter]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    simp [diagonal, ug, wg, hz]
  obtain ⟨f, hf, hmin⟩ := good.exists_min_image (fun f => ∑ i, diagonal u w f i)
    ⟨id, hgood⟩
  have hf' := (Finset.mem_filter.mp hf).2
  refine ⟨f, hf', ?_⟩
  intro i j hne
  by_contra! hneg
  have hg : join f i j ∈ good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => ?_⟩
    rw [diagonal_join u w f i j hne]
    split
    · linarith only [hf' i, hf' j, hneg]
    · split <;> first | exact le_rfl | exact hf' k
  have h := hmin _ hg
  let T := (Finset.univ.erase i).erase j
  have he : ∑ k ∈ T, diagonal u w (join f i j) k = ∑ k ∈ T, diagonal u w f k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨kj, hi⟩ := Finset.mem_erase.mp hk
    rw [diagonal_join u w f i j hne, ite_eq_right (Finset.mem_erase.mp hi).1, ite_eq_right kj]
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.sum_erase_add _ (diagonal u w f) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (diagonal u w (join f i j)) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (diagonal u w f) hj,
    ← Finset.sum_erase_add _ (diagonal u w (join f i j)) hj,
    he, diagonal_join u w f i j hne, diagonal_join u w f i j hne,
    ite_eq_right hne.symm, ite_eq_left rfl, ite_eq_left rfl] at h
  linarith only [h, hneg]

end Merging

open Merging in
/-- Preserve all subset inequalities and both totals while making every
off-diagonal pairing nonnegative. Empty fibres supply zero entries. -/
theorem merge {ι : Type} [Fintype ι] (u w : ι → ℂ) (l : ι → ℝ) (D : ℝ)
    (hz : ∀ i, gram u w i i = 0)
    (hf : ∀ S : Finset ι, 0 < D - (∑ i ∈ S, l i) + ∑ i ∈ S, ∑ j ∈ S, gram u w i j) :
    ∃ (a b : ι → ℂ) (m : ι → ℝ), (∀ i, gram a b i i ≤ 0) ∧
      (∀ i j, i ≠ j → 0 ≤ gram a b i j) ∧ (∑ i, m i) = ∑ i, l i ∧
      (∑ i, ∑ j, gram a b i j) = (∑ i, ∑ j, gram u w i j) ∧
      (∀ S : Finset ι, 0 < D - (∑ i ∈ S, m i) + ∑ i ∈ S, ∑ j ∈ S, gram a b i j) := by
  classical
  obtain ⟨f, hf₁, hf₂⟩ := optimal u w hz
  refine ⟨group f u, group f w, group f l, hf₁, hf₂, ?_, ?_, ?_⟩
  · simpa using grouped f l Finset.univ
  · simpa using grouped_gram f u w Finset.univ
  · intro S
    rw [grouped, grouped_gram]
    exact hf _

end
end MF31.Arc
