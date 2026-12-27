module
public import RA18.FlagVarPower
@[expose] public section

/-! Relating the seven deterministic discrepancies to Boolean drift
on the original frame. Singular bases carry zero mass. -/
noncomputable section
open Matrix Finset
namespace RA18.Volume.FlagVar
open RA18.Volume.Flags (vol)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

theorem score_zero (A : Frame ι r) (B : Finset ι) (x : ℝ) (l k : ℕ)
    (J : Finset ι) (hj : ¬ J ⊆ B) : score (dualRows A B x) l k J = 0 := by
  unfold score
  rw [sum_eq_zero,mul_zero]
  intro T hT
  exact dual_zero A B x T (fun h => hj ((mem_filter.mp hT).2.trans h))

theorem score_times (A : Frame ι r) (B : Finset ι) (hb : 0 < vol A B) (x : ℝ)
    (l k : ℕ) (J : Finset ι) (hj : J ⊆ B) (hc : J.card = l) (hk : l+k ≤ B.card) :
    score (dualRows A B x) l k J * vol A B =
      x^l / (l.factorial:ℝ) * ((up x)^[k] (level A x (l+k)) (B \ J)) := by
  let C := (powersetCard (l+k) (univ : Finset ι)).filter (fun T => J ⊆ T)
  let f := fun T => (rowGram (dualRows A B x) T).det
  have he : (∑ T ∈ C, f T) * vol A B =
      (x^2)^(l+k) * ∑ X ∈ powersetCard ((B \ J).card-k) (B \ J), vol A X := by
    rw [← sum_filter_of_ne (p := fun T => T ⊆ B) (by
      intro T _ hn
      by_contra ht; exact hn (dual_zero A B x T ht)),
      Finset.sum_mul,← subcomplements B J hj l k hc hk,Finset.mul_sum]
    refine sum_congr rfl fun T ht => ?_
    obtain ⟨hm,hs⟩ := mem_filter.mp ht
    exact (dual_det A B hb x T hs).trans (by
      rw [(mem_powersetCard.mp (mem_filter.mp hm).1).2])
  change factorialProd l k * (∑ T ∈ C, f T) * vol A B = _
  rw [mul_assoc,he,up_power _ _ _ _ (by rw [card_sdiff_of_subset hj]; omega)]
  simp only [factorialProd,level,← Finset.mul_sum]
  ring

theorem drift_at (A : Frame ι r) (B : Finset ι) (hb : 0 < vol A B) (x : ℝ)
    (l k : ℕ) (J : Finset ι) (hj : J ⊆ B) (hc : J.card = l) (hk : l+k ≤ B.card) :
    (score (dualRows A B x) l k J - (rowGram (dualRows A B x) J).det) * vol A B =
      x^l / (l.factorial:ℝ) * drift A x l k (B \ J) := by
  have hf : (l.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  rw [sub_mul,score_times A B hb x l k J hj hc hk,dual_det A B hb x J hj,hc,
    drift,Pi.sub_apply,mul_sub]
  congr 1
  rw [level,mul_assoc (l.factorial:ℝ),← mul_assoc,div_mul_cancel₀ _ hf,
    ← mul_assoc,← sq,← pow_mul,← pow_mul,Nat.mul_comm]

theorem weight_defect (A : Frame ι r) (B : Finset ι) (x : ℝ) (hx : 0 < x)
    (l k : ℕ) (hk : l+k ≤ B.card) :
    defect (dualRows A B x) l k * vol A B ≤
      x^l * ∑ J ∈ powersetCard l B, |drift A x l k (B \ J)| := by
  by_cases hb : 0 < vol A B
  · rw [defect,Finset.sum_mul,Finset.mul_sum]
    have he : powersetCard l B =
        (powersetCard l (univ : Finset ι)).filter (fun J => J ⊆ B) := by
      ext J
      simp [and_comm]
    rw [he,← sum_filter_of_ne (p := fun J => J ⊆ B) (by
        intro J _ hn
        by_contra ht
        exact hn (by simp [score_zero A B x l k J ht,dual_zero A B x J ht]))]
    refine sum_le_sum fun J ht => ?_
    obtain ⟨hm,hj⟩ := mem_filter.mp ht
    have hc := (mem_powersetCard.mp hm).2
    rw [← abs_of_pos hb,← abs_mul,drift_at A B hb x l k J hj hc hk,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ x^l / (l.factorial:ℝ))]
    have hf : 1 ≤ (l.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos l
    exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) hf) (abs_nonneg _)
  have hz : vol A B = 0 := le_antisymm (le_of_not_gt hb) (row_psd A B)
  rw [hz,mul_zero]
  positivity

#print axioms weight_defect
end RA18.Volume.FlagVar
