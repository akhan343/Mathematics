module
public import RA18.FlagsDesc
public import RA18.SpinFlags
@[expose] public section

/-! Transfer of the corrected cubic as the lower comparison polynomial
for the finite moment calculation. -/
noncomputable section
open Finset
namespace RA18.Volume.Flags
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

def cubic (k i : ℕ) : ℝ :=
  (29/34 + 1/(4*(k:ℝ))) * (Nat.choose 3 i : ℝ) * (-(31/33:ℝ))^i / i.factorial *
    (if i = 3 then 0 else 1)

lemma choose_ratio {n k : ℕ} (_hk : k ≤ n) :
    (n.choose k : ℝ) = (n.descFactorial k : ℝ) / k.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have hp : (k.factorial:ℝ) ≠ 0 := by positivity
  field_simp

theorem test_cubic (k : ℕ) (ρ : ℝ) (A : Frame ι 3) (d : ι → ℝ) :
    test 3 ρ (cubic k) (coeff A d) =
      (29/34 + 1/(4*(k:ℝ))) * (poly A d (31/33*ρ) + (31/33*ρ)^3) := by
  norm_num [test,cubic,sum_range_succ,Nat.choose,Nat.factorial,poly,coeff_zero]
  ring

theorem test_cubic_pos (k : ℕ) (A : Frame ι r) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (ha : isotropic A d) (L : Finset ι) (hl : ∀ i, i ∉ L → A i = 0)
    {ρ : ℝ} (hp : 0 < ρ) (hb : ρ * (∑ i ∈ L, d i) ≤ 1)
    (hr : 5 ≤ r) : 0 < test r ρ (cubic k) (coeff A d) := by
  have hbudget : Budget d L (r-3+3) ρ⁻¹ := by
    intro J _ _
    apply (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => (hd i).le)).trans
    rwa [← one_div,le_div_iff₀ hp,mul_comm]
  refine descend (by omega : 3 ≤ r) ρ (cubic k) ?_ d hd A ha L hl _ hbudget (.inl (by omega)) ?_
  · intro i _ hi
    simp [cubic,Nat.choose_eq_zero_of_lt hi]
  intro B hB S hS _ hsb
  rw [test_cubic]
  apply mul_pos (by positivity)
  apply spin_base laws B d hB hd S hS _ (by positivity)
  calc
    _ ≤ 31/33*ρ * ρ⁻¹ := mul_le_mul_of_nonneg_left hsb (by positivity)
    _ = 31/33 := by field_simp

theorem transfer {k : ℕ} (hk : 5 ≤ k) (hr : k < r) {ρ b : ℝ}
    (hp : 0 < ρ) (hb : ρ * b ≤ 1) (a : ℕ → ℝ) (hc : compare k (fun i => a i - cubic k i))
    (A : Frame ι r) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (ha : isotropic A d) (hs : Budget d univ (r-k+3) b) :
    0 < test r ρ a (coeff A d) := by
  refine descend hr.le ρ a (by intros; omega) d hd A ha univ (by simp) b hs (.inl hr) ?_
  intro B hB S hS hz hsb
  have hρ := (mul_le_mul_of_nonneg_left hsb hp.le).trans hb
  have h := base_test B d hd hB S hS hz hp hρ hk _ hc
  rw [test_sub,sub_nonneg] at h
  exact (test_cubic_pos k B d hd hB S hS hp hρ hk).trans_le h

#print axioms test_cubic_pos
#print axioms transfer
end RA18.Volume.Flags
