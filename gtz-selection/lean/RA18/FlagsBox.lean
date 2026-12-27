module
public import RA18.FlagsApprox
@[expose] public section

/-! A polynomial on a continuous interval suffices for the
hypergeometric comparison on an integer grid. -/
noncomputable section
open Finset
namespace RA18.Volume.Flags

def fall (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => (x-i) * fall x i

lemma fall_nat (n i : ℕ) : fall n i = (n.descFactorial i : ℝ) := by
  induction i with
  | zero => simp [fall]
  | succ i ih =>
    rw [fall,ih,Nat.descFactorial_succ,Nat.cast_mul]
    by_cases hi : i ≤ n
    · rw [Nat.cast_sub hi]
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n < i)]
    simp

lemma fall_ratio (l k i : ℕ) :
    fall l i / fall k i = (l.choose i : ℝ) / k.choose i := by
  rw [fall_nat,fall_nat,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,Nat.cast_mul,
    mul_div_mul_left _ _ (by positivity : (i.factorial:ℝ) ≠ 0)]

def gap (k R : ℕ) (z x : ℝ) : ℝ :=
  ∑ i ∈ range 6, (low R z i - cubic k i) * (fall x i / fall k i)

def Valid (k R : ℕ) (z : ℝ) : Prop :=
  5 ≤ k ∧ k < R ∧ 0 < z ∧ z ≤ 4 ∧ ∀ x : ℝ, 0 ≤ x → x ≤ k → 0 ≤ gap k R z x

theorem Valid.compare {k R r : ℕ} {z : ℝ} (hv : Valid k R z) (hr : R ≤ r) :
    Flags.compare k (fun i => top r z i - cubic k i) := by
  obtain ⟨hk,hR,hz,hu,h⟩ := hv
  apply compare_top hk (by omega : k < r) (by omega : 0 < R) hr hz hu
  intro l hl
  simpa only [gap,fall_ratio] using h l (by positivity) (by exact_mod_cast hl)

def control (a b x q₀ q₁ q₂ q₃ q₄ q₅ : ℝ) : ℝ :=
  q₀*(b-x)^5 + q₁*(b-x)^4*(x-a) + q₂*(b-x)^3*(x-a)^2 +
  q₃*(b-x)^2*(x-a)^3 + q₄*(b-x)*(x-a)^4 + q₅*(x-a)^5

theorem control_nonneg {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (q₀ q₁ q₂ q₃ q₄ q₅ : ℝ) (h : 0 ≤ q₀ ∧ 0 ≤ q₁ ∧ 0 ≤ q₂ ∧
      0 ≤ q₃ ∧ 0 ≤ q₄ ∧ 0 ≤ q₅) :
    0 ≤ control a b x q₀ q₁ q₂ q₃ q₄ q₅ := by
  obtain ⟨_,_,_,_,_,_⟩ := h
  have ha' := sub_nonneg.mpr ha
  have hb' := sub_nonneg.mpr hb
  unfold control
  positivity

#print axioms Valid.compare
end RA18.Volume.Flags
