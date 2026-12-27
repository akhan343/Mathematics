module
public import Mathlib
@[expose] public section

/-! Weighted selection is closed under joining two families along a common row.
We permit arbitrary rescalings of rows and count at most the specified budget.
The test space X need not be linear. -/
open Finset
noncomputable section
namespace RA18
variable {ι κ X : Type} [Fintype ι] [Fintype κ]

def cost (a : ι → X → ℝ) (c : ι → ℝ) (x : X) (i : ι) := c i * (a i x)^2

def demand (a : ι → X → ℝ) (w c : ι → ℝ) (x : X) :=
  ∑ i, w i * cost a c x i

def Good (a : ι → X → ℝ) (k : ℕ) : Prop :=
  ∀ (w c : ι → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) ≤ 1 → (∀ i, 0 ≤ c i) →
    ∃ s : Finset ι, s.card ≤ k ∧ ∀ x, demand a w c x ≤ ∑ i ∈ s, cost a c x i

def mark (t : X → ℝ) (a : ι → X → ℝ) : Option ι → X → ℝ := Option.elim' t a

/-- Allowed values of the (signed) coefficient of the shared square. -/
def feasible (a : ι → X → ℝ) (k : ℕ) (t : X → ℝ) (w c : ι → ℝ) (b : ℝ) : Set ℝ :=
  {z | ∃ s : Finset ι, s.card ≤ k ∧
    ∀ x, demand a w c x + b * z * (t x)^2 ≤ ∑ i ∈ s, cost a c x i}

lemma feasible_closed (a : ι → X → ℝ) (k : ℕ) (t : X → ℝ) (w c : ι → ℝ) (b : ℝ) :
    IsClosed (feasible a k t w c b) := by
  classical
  have eq : feasible a k t w c b =
      ⋃ s : {s : Finset ι // s.card ≤ k}, ⋂ x : X,
        {z : ℝ | demand a w c x + b * z * (t x)^2 ≤ ∑ i ∈ s.val, cost a c x i} := by
    ext z
    simp [feasible]
  rw [eq]
  exact isClosed_iUnion_of_finite fun s => isClosed_iInter fun x =>
    isClosed_le (by fun_prop) continuous_const

variable {a : ι → X → ℝ} {b : κ → X → ℝ} {t : X → ℝ} {k l : ℕ}

lemma alternatives (ha : Good (mark t a) (k+1)) {w c : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i)
    {p : ℝ} (hp : 0 ≤ p) (hs : p + ∑ i, w i ≤ 1) :
    Set.Ici (0 : ℝ) ⊆ feasible a (k+1) t w c p ∪ feasible a k t w c (p-1) := by
  classical
  intro z hz
  obtain ⟨s,hcard,hd⟩ := ha (Option.elim' p w) (Option.elim' z c)
    (by rintro (_|i); exact hp; exact hw i)
    (by rw [Fintype.sum_option]; exact hs)
    (by rintro (_|i); exact hz; exact hc i)
  have h (x : X) : demand a w c x + p*z*(t x)^2 ≤
      ∑ i ∈ s, cost (mark t a) (Option.elim' z c) x i := by
    specialize hd x
    unfold demand at *
    rw [Fintype.sum_option] at hd
    change p * (z * (t x)^2) + (∑ i, w i * cost a c x i) ≤ _ at hd
    linarith
  have re (x : X) : (∑ i ∈ s.erase none, cost (mark t a) (Option.elim' z c) x i) =
      ∑ i ∈ s.eraseNone, cost a c x i := by
    rw [← map_some_eraseNone, sum_map]
    rfl
  by_cases hn : none ∈ s
  · right
    refine ⟨s.eraseNone, by rw [card_eraseNone_of_mem hn]; omega, fun x => ?_⟩
    specialize h x
    rw [← sum_erase_add _ _ hn, re] at h
    change _ ≤ _ + z * (t x)^2 at h
    linarith
  · left
    refine ⟨s.eraseNone, (card_eraseNone_le s).trans hcard, fun x => ?_⟩
    simpa only [erase_eq_of_notMem hn] using (h x).trans_eq
      (by simpa only [erase_eq_of_notMem hn] using re x :
        (∑ i ∈ s, cost (mark t a) (Option.elim' z c) x i) = ∑ i ∈ s.eraseNone, cost a c x i)

lemma omit_zero (ha : Good (mark t a) (k+1)) {w c : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i)
    {p : ℝ} (hp : 0 ≤ p) (hs : p + ∑ i, w i ≤ 1) :
    (0 : ℝ) ∈ feasible a (k+1) t w c p := by
  rcases alternatives ha hw hc hp hs (show (0:ℝ) ∈ Set.Ici 0 from by simp) with h|⟨s,hs',h⟩
  · exact h
  · exact ⟨s,by omega,by simpa using h⟩

/-- A single scale works with either decision on the marked row. -/
theorem balance (ha : Good (mark t a) (k+1)) (ht : ∃ x, t x ≠ 0)
    {w c : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i)
    {p : ℝ} (hp : 0 < p) (hs : p + ∑ i, w i ≤ 1) :
    ∃ z : ℝ, 0 ≤ z ∧ z ∈ feasible a (k+1) t w c p ∧ z ∈ feasible a k t w c (p-1) := by
  obtain ⟨x,hx⟩ := ht
  have hpos : 0 < p * (t x)^2 := mul_pos hp (sq_pos_of_ne_zero hx)
  let C := ∑ i, cost a c x i
  have hC : 0 ≤ C := sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  let z := (C + 1) / (p * (t x)^2)
  have hz : 0 ≤ z := by unfold z; positivity
  have hcov := alternatives ha hw hc hp.le hs
  have hlarge : z ∈ feasible a k t w c (p-1) := by
    rcases hcov hz with ⟨s,_,h⟩|h
    · have hsum : (∑ i ∈ s, cost a c x i) ≤ C :=
        sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ =>
          mul_nonneg (hc i) (sq_nonneg _)
      have hn : 0 ≤ demand a w c x := sum_nonneg fun i _ =>
        mul_nonneg (hw i) (mul_nonneg (hc i) (sq_nonneg _))
      have eq : z * (p * (t x)^2) = C + 1 := div_mul_cancel₀ _ hpos.ne'
      linarith [h x]
    · exact h
  exact isPreconnected_closed_iff.mp isPreconnected_Ici _ _
    (feasible_closed ..) (feasible_closed ..) hcov
    ⟨0, by simp, omit_zero ha hw hc hp.le hs⟩ ⟨z,hz,hlarge⟩

lemma merge_of_choices {w c : ι ⊕ κ → ℝ} {z p q : ℝ} (hpq : p + q = 0)
    (ha : z ∈ feasible a k t (w ∘ Sum.inl) (c ∘ Sum.inl) p)
    (hb : z ∈ feasible b l t (w ∘ Sum.inr) (c ∘ Sum.inr) q) :
    ∃ s : Finset (ι ⊕ κ), s.card ≤ k+l ∧
      ∀ x, demand (Sum.elim a b) w c x ≤ ∑ i ∈ s, cost (Sum.elim a b) c x i := by
  obtain ⟨u,hu,h⟩ := ha
  obtain ⟨v,hv,g⟩ := hb
  refine ⟨u.disjSum v, by rw [card_disjSum]; omega, fun x => ?_⟩
  unfold demand
  rw [Fintype.sum_sum_type, sum_disjSum]
  change demand a (w ∘ Sum.inl) (c ∘ Sum.inl) x + demand b (w ∘ Sum.inr) (c ∘ Sum.inr) x ≤
    (∑ i ∈ u, cost a (c ∘ Sum.inl) x i) + ∑ i ∈ v, cost b (c ∘ Sum.inr) x i
  linarith [h x,g x,congrArg (fun y : ℝ => y*z*(t x)^2) hpq]

/-- Two families joined and then deprived of their common row save one selection. -/
theorem glue (ha : Good (mark t a) (k+1)) (hb : Good (mark t b) (l+1))
    (ht : ∃ x, t x ≠ 0) : Good (Sum.elim a b) (k+l+1) := by
  intro w c hw hs hc
  rw [Fintype.sum_sum_type] at hs
  let p := ∑ i : ι, w (.inl i)
  have hp : 0 ≤ p := sum_nonneg fun i _ => hw _
  have hq : 0 ≤ 1-p := by
    have hn : 0 ≤ ∑ i : κ, w (.inr i) := sum_nonneg fun i _ => hw _
    unfold p; linarith
  have hA : 1-p + ∑ i, (w ∘ Sum.inl) i ≤ 1 := by change 1-p+p ≤ 1; linarith
  have hB : p + ∑ i, (w ∘ Sum.inr) i ≤ 1 := hs
  have wa : ∀ i, 0 ≤ (w ∘ Sum.inl) i := fun i => hw _
  have wb : ∀ i, 0 ≤ (w ∘ Sum.inr) i := fun i => hw _
  have ca : ∀ i, 0 ≤ (c ∘ Sum.inl) i := fun i => hc _
  have cb : ∀ i, 0 ≤ (c ∘ Sum.inr) i := fun i => hc _
  rcases lt_or_eq_of_le hq with hq'|hq'
  · obtain ⟨z,hz,h1,h2⟩ := balance ha ht wa ca hq' hA
    rcases alternatives hb wb cb hp hB hz with h3|h3
    · exact merge_of_choices (k := k) (l := l+1) (p := 1-p-1) (q := p) (by ring) h2 h3
    · rw [show k+l+1=k+1+l by omega]
      exact merge_of_choices (by ring) h1 h3
  · obtain ⟨z,hz,h1,h2⟩ := balance hb ht wb cb (show 0 < p by linarith) hB
    rcases alternatives ha wa ca hq hA hz with h3|h3
    · rw [show k+l+1=k+1+l by omega]
      exact merge_of_choices (by ring) h3 h2
    · exact merge_of_choices (k := k) (l := l+1) (p := 1-p-1) (q := p) (by ring) h3 h1

end RA18
