module
public import RA18.AngleClosed
@[expose] public section

/-! The linear criterion does not require orthogonality of the
negative part. Apply Cauchy--Schwarz with the circle weights. -/
noncomputable section
open Matrix Finset Complex
namespace RA18.Angle.Circle
variable {ι : Type*} [Fintype ι] {x y : ι → ℝ} {N : Matrix ι ι ℝ}

theorem free_bound (h : Data x y 0) (hN : N.PosSemidef)
    (g : ι → ℝ) (hn : ∀ i, 0 ≤ g i) (hg : ∀ i, g i ≤ plane x y i i)
    (hH : 1 ≤ ∑ i, g i)
    (hbad : ∀ i j, i ≠ j → g i*g j ≤ (plane x y i j - N i j)^2) :
    ∑ i, g i ≤ 1 + size N := by
  obtain ⟨f,hf,he⟩ := circle_test h g hn hg hH
  let w := fun i j => 1-dp (f i) (f j)
  let P := plane x y
  have hw (i j) : 0 ≤ w i j := sub_nonneg.mpr (dp_le _ _ (hf i) (hf j))
  have hw0 (i) : w i i = 0 := by unfold w; rw [dp_self,hf,sub_self]
  have h₁ : (∑ i, ∑ j, w i j * P i j ^ 2) ≤ 1 - normSq (mean g f) := by
    have ht : ∑ i, ∑ j, P i j ^ 2 = 2 := by simp only [P,h.proj,diagonal h]
    calc
      _ = 2 - energy P f := by
        rw [← ht,energy]
        simp only [← Finset.sum_sub_distrib]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold w; ring
      _ ≤ _ := by unfold P; linarith only [he]
  have h₂ : (∑ i, ∑ j, w i j * N i j ^ 2) ≤ size N ^ 2 := by
    calc
      _ = size N ^ 2 - energy N f := by
        rw [size_sq,energy]
        simp only [← Finset.sum_sub_distrib]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold w; ring
      _ ≤ _ := sub_le_self _ (energy_nn hN _)
  have h₃ : (∑ i, ∑ j, w i j * (P i j * N i j))^2 ≤ size N ^ 2 := by
    have hp (i j) : 0 ≤ w i j * P i j^2 := mul_nonneg (hw _ _) (sq_nonneg _)
    have hq (i j) : 0 ≤ w i j * N i j^2 := mul_nonneg (hw _ _) (sq_nonneg _)
    have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (ι × ι))
      (r := fun p => w p.1 p.2 * (P p.1 p.2 * N p.1 p.2))
      (f := fun p => w p.1 p.2 * P p.1 p.2 ^ 2)
      (g := fun p => w p.1 p.2 * N p.1 p.2 ^ 2)
      (fun _ _ => hp _ _) (fun _ _ => hq _ _) (fun _ _ => le_of_eq (by ring))
    simp only [Fintype.sum_prod_type] at hcs
    refine hcs.trans ?_
    have hv := h₁.trans (sub_le_self _ (normSq_nonneg _))
    exact (mul_le_mul hv h₂ (sum_nonneg fun i _ => sum_nonneg fun j _ => hq i j)
      zero_le_one).trans_eq (one_mul _)
  have h₄ : (∑ i, g i)^2 - normSq (mean g f) ≤
      (∑ i, ∑ j, w i j * P i j ^ 2)
      - 2*(∑ i, ∑ j, w i j * (P i j * N i j))
      + (∑ i, ∑ j, w i j * N i j ^ 2) := by
    rw [sq,mean_sq]
    simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst j
      rw [hw0,dp_self,hf]
      norm_num
    have hb := mul_le_mul_of_nonneg_left (hbad i j hij) (hw i j)
    unfold w P at *
    linarith only [hb]
  have hs := size_nn N
  have hc : -(size N) ≤ ∑ i, ∑ j, w i j * (P i j * N i j) := by
    nlinarith only [hs,h₃]
  nlinarith only [h₁,h₂,h₄,hs,hc,hH]

#print axioms free_bound
end RA18.Angle.Circle
