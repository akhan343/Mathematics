module
public import RA18.FlagsCount
@[expose] public section

/-! Cauchy--Schwarz applied to extending a partial Gram determinant
controls all higher terms omitted by the comparison. -/
noncomputable section
open Finset
namespace RA18.Volume.Flags
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ℕ}

lemma budget_extra (hk : 1 ≤ k) (hr : r ≤ Fintype.card ι)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) {b : ℝ} (hb : 0 < b)
    (hs : Budget d univ (r-k+3) b) (J : Finset ι) (hj : J.card < r) :
    ∑ i ∈ Jᶜ, d i ≤ ((r-J.card:ℕ):ℝ) * b := by
  have hs' (T : Finset ι) (hc : T.card = r-k) : ∑ i ∈ Tᶜ, d i ≤ b := by
    rw [compl_eq_univ_sdiff]
    exact hs T (subset_univ _) (by omega)
  rcases le_total (r-k) J.card with h|h
  · obtain ⟨T,hT,hc⟩ := exists_subset_card_eq h
    have hsub : Jᶜ ⊆ Tᶜ := compl_subset_compl.mpr hT
    have hx := (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (hd i).le)).trans (hs' T hc)
    exact hx.trans (le_mul_of_one_le_left hb.le (by exact_mod_cast (by omega : 1 ≤ r-J.card)))
  have h₁ (i : ι) : d i ≤ b := by
    have hcard : r-k ≤ (univ.erase i : Finset ι).card := by
      rw [card_erase_of_mem (mem_univ i),card_univ]
      omega
    obtain ⟨S,hS,hc⟩ := exists_subset_card_eq hcard
    have hi : i ∈ Sᶜ := mem_compl.mpr (fun he => notMem_erase i _ (hS he))
    exact (single_le_sum (f := d) (fun j _ => (hd j).le) hi).trans (hs' S hc)
  obtain ⟨T,hT,_,hc⟩ := exists_subsuperset_card_eq (subset_univ J) h
    (by rw [card_univ]; omega)
  have he : Jᶜ = Tᶜ ∪ (T \ J) := by
    ext i
    simp
    specialize @hT i
    tauto
  have hdis : Disjoint Tᶜ (T \ J) :=
    disjoint_left.mpr fun i hi hs'' => (mem_compl.mp hi) (mem_sdiff.mp hs'').1
  rw [he,sum_union hdis]
  refine (add_le_add (hs' T hc) (sum_le_sum (s := T \ J) (fun i _ => h₁ i))).trans ?_
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hT,hc]
  have hx : (1:ℝ)+((r-k-J.card:ℕ):ℝ) ≤ (r-J.card:ℕ) := by
    exact_mod_cast (by omega : 1+(r-k-J.card) ≤ r-J.card)
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hx hb.le

lemma extension_sq (A : Frame ι r) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (ha : isotropic A d) (J : Finset ι) (hj : J.card < r) {b : ℝ}
    (hJ : ∑ i ∈ Jᶜ, d i ≤ ((r-J.card:ℕ):ℝ) * b) :
    ((r-J.card:ℕ):ℝ) * vol A J^2 ≤ b * extend d (fun K => vol A K^2) J := by
  have he : (∑ i ∈ Jᶜ, d i * vol A (insert i J)) =
      ((r-J.card:ℕ):ℝ) * vol A J := by
    rw [← vol_extend A d hd ha J,← sum_filter_of_ne (s := univ)
      (p := (fun i => i ∉ J)) (by
        intro i _ hi
        by_contra h
        exact hi (by simp [show i ∈ J by tauto]))]
    rw [show univ.filter (fun i => i ∉ J) = Jᶜ by ext; simp]
    apply sum_congr rfl
    intro i hi
    simp [mem_compl.mp hi]
  have hg : (∑ i ∈ Jᶜ, d i * vol A (insert i J)^2) =
      extend d (fun K => vol A K^2) J := by
    rw [extend,show Jᶜ = univ.filter (fun i => i ∉ J) by ext; simp,sum_filter]
    simp
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul Jᶜ
    (r := fun i => d i * vol A (insert i J))
    (f := d) (g := fun i => d i * vol A (insert i J)^2)
    (fun i _ => (hd i).le) (fun i _ => mul_nonneg (hd i).le (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))
  have hn := sum_nonneg (s := Jᶜ) (fun i _ =>
    mul_nonneg (hd i).le (sq_nonneg (vol A (insert i J))))
  have hi := hc.trans (mul_le_mul_of_nonneg_right hJ hn)
  rw [he,hg] at hi
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (r-J.card:ℕ) by exact_mod_cast Nat.sub_pos_of_lt hj)
  linarith only [hi]

theorem adjacent (hk : 1 ≤ k) (hr : r ≤ Fintype.card ι)
    (A : Frame ι r) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (ha : isotropic A d) {b : ℝ} (hb : 0 < b) (hs : Budget d univ (r-k+3) b)
    {j : ℕ} (hj : j < r) :
    ((r-j:ℕ):ℝ) * coeff A d j ≤ b * (((j:ℝ)+1)*coeff A d (j+1)) := by
  change _ ≤ b * (((j:ℝ)+1)*total d (j+1) (fun S => vol A S^2))
  rw [← total_extend,coeff,total,mul_sum,mul_sum]
  apply sum_le_sum
  intro J hJ
  have hc := (mem_powersetCard.mp hJ).2
  have hj' : J.card < r := hc ▸ hj
  have h := extension_sq A d hd ha J hj' (budget_extra hk hr hd hb hs J hj')
  rw [hc] at h
  rw [sqmass,mul_left_comm,mul_left_comm b]
  exact mul_le_mul_of_nonneg_left h (prod_nonneg fun i _ => (hd i).le)

#print axioms adjacent
end RA18.Volume.Flags
