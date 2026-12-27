module
public import RA18.Ellipsoid
@[expose] public section
/-! Testing whole simplices of weights by chains of subsets. -/
open Matrix Finset
noncomputable section
namespace RA18
variable {ι : Type} [Fintype ι] {r : ℕ}

def upper (w : ι → ℝ) (s : Finset ι) :=
  ∀ i ∈ s, ∀ j, w i ≤ w j → j ∈ s

omit [Fintype ι] in
lemma upper_nested (w : ι → ℝ) (s t : Finset ι) (hs : upper w s) (ht : upper w t) :
    s ⊆ t ∨ t ⊆ s := by
  by_cases h : s ⊆ t
  · exact Or.inl h
  obtain ⟨i,hi,hni⟩ := not_subset.mp h
  exact Or.inr fun j hj => hs i hi j (le_of_not_ge fun he => hni (ht j hj i he))

omit [Fintype ι] in
lemma upper_sum (w f : ι → ℝ) (hu : ∀ s, upper w s → 0 ≤ ∑ i ∈ s, f i)
    (s : Finset ι) (hs : upper w s) (a : ℝ) (ha : ∀ i ∈ s, a ≤ w i) :
    0 ≤ ∑ i ∈ s, (w i - a) * f i := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hne
    · simp [he]
    obtain ⟨i,hi,hmin⟩ := exists_min_image s w hne
    let t := s.filter fun j => w i < w j
    have ht : t ⊂ s := ssubset_iff_of_subset (filter_subset _ _ ) |>.mpr
      ⟨i,hi,by simp⟩
    have hu' : upper w t := by
      intro j hj k hk
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hs j h₁ k hk,h₂.trans_le hk⟩
    have h₁ := ih t ht hu' (w i) fun j hj => (mem_filter.mp hj).2.le
    have h₂ := mul_nonneg (sub_nonneg.mpr (ha i hi)) (hu s hs)
    have he : ∑ j ∈ t, (w j - w i)*f j = ∑ j ∈ s, (w j - w i)*f j := by
      apply sum_subset (filter_subset _ _)
      intro j hj hn
      have h := le_of_not_gt fun h => hn (mem_filter.mpr ⟨hj,h⟩)
      rw [le_antisymm h (hmin _ hj),sub_self,zero_mul]
    rw [he] at h₁
    simp only [sub_mul,sum_sub_distrib,← mul_sum] at h₁ h₂ ⊢
    linarith

def ChainCover (A : Frame ι r) : Prop :=
  ∀ C : Finset (Finset ι), (∀ s ∈ C, ∀ t ∈ C, s ⊆ t ∨ t ⊆ s) →
    ∃ I : Finset ι, I.card ≤ r ∧ ∀ s ∈ C, ∀ x,
      ∑ i ∈ s, ((A *ᵥ x) i)^2 ≤ (s.card : ℝ) * ∑ i ∈ I, ((A *ᵥ x) i)^2

theorem weighted_of_chain (A : Frame ι r) (h : ChainCover A)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i ≤ 1) : Weighted A w := by
  classical
  let C := univ.filter (upper w)
  have hn : ∀ s ∈ C, ∀ t ∈ C, s ⊆ t ∨ t ⊆ s :=
    fun s hs t ht => upper_nested w s t (mem_filter.mp hs).2 (mem_filter.mp ht).2
  obtain ⟨I,hI,hh⟩ := h C hn
  refine ⟨I,hI,fun x => ?_⟩
  let v := fun i => ((A *ᵥ x) i)^2
  let a := ∑ i ∈ I, v i
  have hu (s) (hs : upper w s) : 0 ≤ ∑ i ∈ s, (a-v i) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    exact sub_nonneg.mpr (hh s (mem_filter.mpr ⟨mem_univ _,hs⟩) x)
  have hge := upper_sum w (fun i => a-v i) hu univ
    (fun _ _ j _ => mem_univ j) 0 (fun i _ => hw i)
  simp only [sub_zero,mul_sub,sum_sub_distrib,← sum_mul] at hge
  have hp : 0 ≤ a := sum_nonneg fun _ _ => sq_nonneg _
  exact (sub_nonneg.mp hge).trans (mul_le_of_le_one_left hp hm)

/-- Only six original rows with an invertible design and positive
interpolant require chain tests. This condition is sufficient. -/
theorem weighted_of_six_chains (A : Frame ι 3)
    (hc : ∀ s : Finset ι, s.card = 6 →
      let B := A.submatrix (fun i : s => i.val) id
      full (design B) → (∃ z, design B *ᵥ z = 1 ∧ positiveQuad z) → ChainCover B)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i ≤ 1) : Weighted A w := by
  by_contra h
  obtain ⟨s,hs,hf,hq,u,hu,ht,hb⟩ := ellipsoid_reduction A w hw hm h
  exact hb (weighted_of_chain _ (hc s hs hf hq) _ hu ht)
end RA18
