module
public import RA18.FlagsRows
@[expose] public section

/-! Counting ordered samples from a weighted finite set. -/
noncomputable section
open Finset
namespace RA18.Volume.Flags
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

def total (w : ι → ℝ) (k : ℕ) (F : Finset ι → ℝ) :=
  ∑ J ∈ powersetCard k (univ : Finset ι), (∏ i ∈ J, w i) * F J

lemma total_extend (w : ι → ℝ) (k : ℕ) (F : Finset ι → ℝ) :
    total w k (extend w F) = ((k:ℝ)+1) * total w (k+1) F := by
  let B (S : Finset ι) := (∏ j ∈ S, w j) * F S
  have he (i : ι) :
      (∑ J ∈ powersetCard k univ, (∏ j ∈ J, w j) *
        (if i ∈ J then 0 else w i * F (insert i J))) =
      ∑ S ∈ powersetCard (k+1) univ with i ∈ S, B S := by
    rw [← sum_subset (filter_subset (fun J => i ∉ J) (powersetCard k univ))
      (fun J hj hn => by
        have hx : i ∈ J := by by_contra h; exact hn (mem_filter.mpr ⟨hj,h⟩)
        simp [hx])]
    apply sum_bij (fun J _ => insert i J)
    · intro J hJ
      obtain ⟨hm,hne⟩ := mem_filter.mp hJ
      simp [hne,(mem_powersetCard.mp hm).2]
    · intro J hJ K hK h
      simpa [(mem_filter.mp hJ).2,(mem_filter.mp hK).2] using congrArg (fun S => S.erase i) h
    · intro S hS
      obtain ⟨hm,hi⟩ := mem_filter.mp hS
      exact ⟨S.erase i,by simp [card_erase_of_mem hi,(mem_powersetCard.mp hm).2],insert_erase hi⟩
    · intro J hJ
      have hi := (mem_filter.mp hJ).2
      simp [B,hi]
      ring
  simp only [total,extend,Finset.mul_sum]
  rw [sum_comm]
  simp only [he,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S hs
  rw [← sum_filter]
  simp [B,(mem_powersetCard.mp hs).2]

omit [DecidableEq ι] in
lemma density_sum (w : ι → ℝ) (hw : ∑ i, w i = 1) :
    ∑ x : τ → ι, density w x = 1 := by
  simpa [density,hw] using (Fintype.prod_sum (fun (_ : τ) (i : ι) => w i)).symm

lemma labels_sum (w : ι → ℝ) (hw : ∑ i, w i = 1)
    (S : Finset τ) (F : Finset ι → ℝ) :
    ∑ x, density w x * labels F S x = (S.card.factorial : ℝ) * total w S.card F := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    simp [labels,total,← sum_mul,density_sum w hw]
  | @insert j S hj ih =>
    have h := avg_symm w j (labels F (insert j S)) (fun _ => 1)
    rw [avg_label w F S hj] at h
    have hc : avg w j (fun _ => 1) = (fun _ => 1) := by ext x; simp [avg,hw]
    rw [hc] at h
    simp only [bracket,mul_one] at h
    rw [← h,ih,total_extend,card_insert_of_notMem hj,Nat.factorial_succ]
    push_cast
    ring

variable {r : ℕ}

/-- We can complete any subprobability on the nonzero labels by
putting the remaining mass on a zero row. -/
theorem pad (A : Frame ι r) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (L : Finset ι) (hl : ∀ i, i ∉ L → A i = 0) (hz : ∃ i, i ∉ L)
    {ρ : ℝ} (hp : 0 < ρ) (hb : ρ * (∑ i ∈ L, d i) ≤ 1) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, A i ≠ 0 → w i = ρ * d i) := by
  obtain ⟨i,hi⟩ := hz
  let w (j : ι) := (if j ∈ L then ρ * d j else 0) +
    if j = i then 1 - ρ * (∑ k ∈ L, d k) else 0
  refine ⟨w,?_,?_,?_⟩
  · intro j
    apply add_nonneg
    · split
      · exact (mul_pos hp (hd j)).le
      exact le_rfl
    · split
      · exact sub_nonneg.mpr hb
      exact le_rfl
  · simp only [w,sum_add_distrib]
    rw [← sum_filter,show univ.filter (fun j => j ∈ L) = L by ext; simp]
    simp [← Finset.mul_sum]
  intro j hj
  have hm : j ∈ L := by by_contra h; exact hj (hl _ h)
  have hne : j ≠ i := by rintro rfl; contradiction
  simp [w,hm,hne]

lemma vol_norm (A : Frame ι r) (d w : ι → ℝ) (hw : ∑ i, w i = 1)
    (ρ : ℝ) (hm : ∀ i, A i ≠ 0 → w i = ρ * d i) (S : Finset τ) :
    bracket (density w) (labels (vol A) S) (labels (vol A) S) =
      (S.card.factorial : ℝ) * (ρ ^ S.card * coeff A d S.card) := by
  have he (x : τ → ι) : labels (vol A) S x * labels (vol A) S x =
      labels (fun J => vol A J ^ 2) S x := by
    unfold labels
    split <;> simp [sq]
  simp only [bracket,he,labels_sum w hw]
  congr 1
  rw [total,coeff,mul_sum]
  apply sum_congr rfl
  intro J hj
  by_cases hn : ∀ i ∈ J, A i ≠ 0
  · have hew := prod_congr (rfl : J = J) (fun i hi => hm i (hn i hi))
    rw [hew,prod_mul_distrib,prod_const,(mem_powersetCard.mp hj).2]
    unfold vol sqmass
    ring
  push Not at hn
  obtain ⟨i,hi,hz⟩ := hn
  simp [vol_at_zero A hz hi,zero_sqmass A d hz hi]

#print axioms labels_sum
#print axioms vol_norm
end RA18.Volume.Flags
