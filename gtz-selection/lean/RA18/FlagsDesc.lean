module
public import RA18.FlagsCompare
@[expose] public section

/-! Transport any linear test of the first six normalized coefficients
through orthogonal contraction. -/
noncomputable section
open Finset Matrix
namespace RA18.Volume.Flags
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

theorem sum_test (A : Frame ι (r+1)) (d : ι → ℝ)
    (ρ : ℝ) (a : ℕ → ℝ) (hr : ∀ i ≤ 5, r < i → a i = 0) :
    (∑ j, test r ρ a (slice A d j)) =
      ((r:ℝ)+1) * test (r+1) ρ a (coeff A d) := by
  unfold test
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i hi
  by_cases hir : i ≤ r
  case neg =>
    rw [mem_range] at hi
    simp [hr i (by omega) (by omega)]
  rw [← sum_div,← Finset.mul_sum,sum_slice,show r-i+1 = r+1-i by omega,
    ← Nat.cast_succ,← Nat.cast_succ]
  have h₁ : (0:ℝ) < (r.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hir
  have h₂ : (0:ℝ) < ((r+1).choose i : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : i ≤ r+1)
  have e : (r.choose i : ℝ) * (r + 1 : ℕ) = (((r+1).choose i : ℕ) : ℝ) * (r+1-i : ℕ) := by
    exact_mod_cast Nat.choose_mul_succ_eq r i
  rw [show (r-i).succ = r+1-i by omega]
  field_simp
  linear_combination -(a i * ρ^i * coeff A d (r+1-i)) * e

theorem descend {k : ℕ} (hr : k ≤ r) (ρ : ℝ) (a : ℕ → ℝ)
    (hk : ∀ i ≤ 5, k < i → a i = 0)
    (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (A : Frame ι r) (ha : isotropic A d) (L : Finset ι) (hl : ∀ i, i ∉ L → A i = 0)
    (b : ℝ) (hs : Budget d L (r-k+3) b) (hz : k < r ∨ ∃ i, i ∉ L)
    (h : ∀ B : Frame ι k, isotropic B d → ∀ S : Finset ι,
      (∀ i, i ∉ S → B i = 0) → (∃ i, i ∉ S) → (∑ i ∈ S, d i) ≤ b →
      0 < test k ρ a (coeff B d)) :
    0 < test r ρ a (coeff A d) := by
  induction r, hr using Nat.le_induction generalizing L with
  | base =>
    have hb := hs ∅ (empty_subset L) (by simp)
    rw [sdiff_empty] at hb
    exact h A ha L hl (hz.resolve_left (lt_irrefl _)) hb
  | succ r hr ih =>
    have hp (i : ι) (hi : A i ≠ 0) : 0 < test r ρ a (slice A d i) := by
      obtain ⟨B,hB,hc⟩ := contraction ι r A d ha i hi
      have hmem : i ∈ L := by by_contra hh; exact hi (hl i hh)
      rw [show slice A d i = fun j => (d i * (A i ⬝ᵥ A i)^2) * coeff B d j
        from funext (slice_eq A B i hc d),test_smul]
      apply mul_pos (mul_pos (hd i) (pow_pos (self_pos hi) 2))
      refine ih B hB (L.erase i) ?_ ?_ (.inr ⟨i,notMem_erase i _⟩)
      · intro j hj
        by_cases he : j = i
        · exact he.symm ▸ hc.1
        exact kills A B i hi hc j (hl j (fun hm => hj (mem_erase.mpr ⟨he,hm⟩)))
      rw [show r+1-k+3 = r-k+3+1 by omega] at hs
      exact budget_step (by omega) hs hmem
    have hn : ∃ i, A i ≠ 0 := by
      by_contra! he
      have H := congrArg (fun X : Matrix (Fin (r+1)) (Fin (r+1)) ℝ => X 0 0) ha
      simp [Matrix.sum_apply,vecMulVec,he] at H
    obtain ⟨i,hi⟩ := hn
    have hpos : 0 < ∑ j, test r ρ a (slice A d j) := by
      refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ _,hp i hi⟩
      by_cases hj : A j = 0
      · have hzj : slice A d j = 0 := by
          ext t
          exact sum_eq_zero fun _ hS => zero_sqmass A d hj (mem_filter.mp hS).2
        rw [hzj,test_zero]
      exact (hp j hj).le
    rw [sum_test A d ρ a (fun i hi hx => hk i hi (by omega))] at hpos
    exact pos_of_mul_pos_right hpos (by positivity)

#print axioms descend
end RA18.Volume.Flags
