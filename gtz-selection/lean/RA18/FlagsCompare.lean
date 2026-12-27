module
public import RA18.FlagsGram
@[expose] public section

/-! Positive coefficient tests in a contracted dimension. -/
noncomputable section
open Finset
namespace RA18.Volume.Flags
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- A five-term test together with its constant term. -/
def test (r : ℕ) (ρ : ℝ) (a M : ℕ → ℝ) :=
  ∑ i ∈ range 6, a i * i.factorial * ρ^i * M (r-i) / r.choose i

def compare (d : ℕ) (a : ℕ → ℝ) :=
  ∀ l ≤ d, 0 ≤ ∑ i ∈ range 6, a i * ((l.choose i : ℝ) / d.choose i)

private def column (d : ℕ) (a : ℕ → ℝ) (i : ℕ) :=
  if i ≤ 5 then a i / d.choose i else 0

private lemma col_nonneg (a : ℕ → ℝ) (h : compare r a) :
    ∀ l ≤ r, 0 ≤ score l (column r a) (fun _ => 1) := by
  intro l hl
  have he : score l (column r a) (fun _ => 1) =
      ∑ i ∈ range 6, a i * ((l.choose i : ℝ) / r.choose i) := by
    let f (i : ℕ) := column r a i * l.choose i * 1
    change ∑ i ∈ range (l+1), f i = _
    have hs : (∑ i ∈ range (l+1), f i) = ∑ i ∈ range 6, f i := by
      rcases le_total (l+1) 6 with h₁|h₁
      · apply sum_subset (range_mono h₁)
        intro i _ hi
        rw [mem_range] at hi
        simp [f,Nat.choose_eq_zero_of_lt (by omega : l < i)]
      symm
      apply sum_subset (range_mono h₁)
      intro i _ hi
      rw [mem_range] at hi
      simp [f,column,show ¬ i ≤ 5 by omega]
    rw [hs]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    simp only [f,column,ite_eq_left (by omega : i ≤ 5)]
    ring
  rw [he]
  exact h l hl

private lemma col_score (hr : 5 ≤ r) (ρ : ℝ) (a M : ℕ → ℝ) :
    score r (column r a) (moments r ρ M) =
      ρ ^ r * r.factorial * test r ρ a M := by
  rw [score,← sum_subset (range_mono (by omega : 6 ≤ r+1)) (by
    intro i _ hi
    rw [mem_range] at hi
    simp [column,show ¬ i ≤ 5 by omega])]
  rw [test,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have hir : i ≤ r := by omega
  have hfact : (r.factorial:ℝ) = (r.choose i : ℝ) * i.factorial * (r-i).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hir).symm
  simp only [moments,column,ite_eq_left (by omega : i ≤ 5)]
  rw [hfact]
  ring

theorem base_test (A : Frame ι r) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (ha : isotropic A d) (L : Finset ι) (hl : ∀ i, i ∉ L → A i = 0)
    (hz : ∃ i, i ∉ L) {ρ : ℝ} (hp : 0 < ρ) (hb : ρ * (∑ i ∈ L, d i) ≤ 1)
    (hr : 5 ≤ r) (a : ℕ → ℝ) (h : compare r a) :
    0 ≤ test r ρ a (coeff A d) := by
  have he := frame_score A d hd ha L hl hz hp hb _ (col_nonneg a h)
  rw [col_score hr] at he
  exact nonneg_of_mul_nonneg_right he (by positivity)

lemma test_sub (r : ℕ) (ρ : ℝ) (a b M : ℕ → ℝ) :
    test r ρ (fun i => a i - b i) M = test r ρ a M - test r ρ b M := by
  simp only [test,sub_mul,sub_div,sum_sub_distrib]

lemma test_smul (r : ℕ) (ρ t : ℝ) (a M : ℕ → ℝ) :
    test r ρ a (fun i => t * M i) = t * test r ρ a M := by
  simp only [test,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma test_zero (r : ℕ) (ρ : ℝ) (a : ℕ → ℝ) : test r ρ a 0 = 0 := by
  simp [test]

#print axioms base_test
end RA18.Volume.Flags
