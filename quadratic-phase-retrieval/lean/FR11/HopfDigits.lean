module
public import Mathlib

/-!
# An explicit list of lacunary real parameters

At step m, add 1 / 2^((m+2)!) to coordinate floor(sqrt m) modulo N.
An entire stretch of 2s+1 consecutive additions updates only coordinate
s modulo N. The stretches are used for univariate polynomial interpolation.
-/

@[expose] public section
noncomputable section
namespace FR11.Hopf.Digits
open Filter Topology

def den : ℕ → ℕ
  | 0 => 2
  | n+1 => (den n)^(n+2)

theorem den_factorial (n : ℕ) : den n = 2 ^ (n+1).factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [den,ih,← pow_mul,Nat.factorial_succ (n+1),Nat.mul_comm _ (n+1+1)]

theorem den_two (n : ℕ) : 2 ≤ den n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [den]
    exact ih.trans (le_self_pow₀ (by omega) (by omega))

theorem den_growth (n : ℕ) : 2*den n ≤ den (n+1) := by
  have h := den_two n
  rw [den]
  calc
    _ ≤ den n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem den_ge (n : ℕ) : n + 2 ≤ den n := by
  induction n with
  | zero => exact den_two _
  | succ n ih => have := den_growth n; omega

theorem den_pos (n : ℕ) : 0 < (den n : ℝ) := by
  have : 0 < den n := by have := den_two n; omega
  exact_mod_cast this

theorem den_ge_real (n : ℕ) : (n : ℝ) + 2 ≤ den n := by exact_mod_cast den_ge n

variable {N : ℕ}

def digit (i : Fin N) (m : ℕ) : ℝ :=
  if m.sqrt % N = i.val then 1/(den (m+1) : ℝ) else 0

def trunc (m : ℕ) (i : Fin N) : ℝ := ∑ k ∈ Finset.range m, digit i k

def value (i : Fin N) : ℝ := ∑' k, digit i k

theorem digit_nonneg (i : Fin N) (m : ℕ) : 0 ≤ digit i m := by
  unfold digit
  split <;> positivity

theorem digit_le (i : Fin N) (m : ℕ) : digit i m ≤ 1/(den (m+1) : ℝ) := by
  unfold digit
  split <;> first | exact le_rfl | positivity

theorem partial_tail (i : Fin N) (m t : ℕ) :
    (∑ j ∈ Finset.range t, digit i (j+m)) ≤ 2 / (den (m+1) : ℝ) := by
  induction t generalizing m with
  | zero => simp; positivity
  | succ t ih =>
    rw [Finset.sum_range_succ',zero_add]
    simp only [show ∀ j : ℕ, j+1+m = j+(m+1) from fun j => by omega]
    have hh : 2/(den (m+1+1) : ℝ) ≤ 1/(den (m+1) : ℝ) := by
      rw [div_le_div_iff₀ (den_pos _) (den_pos _),one_mul]
      exact_mod_cast den_growth (m+1)
    exact (add_le_add ((ih (m+1)).trans hh) (digit_le i m)).trans_eq (by ring)

theorem summable (i : Fin N) : Summable (digit i) :=
  summable_of_sum_range_le (digit_nonneg i) (partial_tail i 0)

theorem trunc_tendsto (i : Fin N) : Tendsto (fun n => trunc n i) atTop (𝓝 (value i)) :=
  (summable i).hasSum.tendsto_sum_nat

theorem trunc_close (i : Fin N) (m : ℕ) :
    |trunc m i - value i| * (den (m+1) : ℝ) ≤ 2 := by
  have ht : trunc m i + (∑' k, digit i (k+m)) = value i :=
    (summable i).sum_add_tsum_nat_add m
  rw [← ht,sub_add_cancel_left,abs_neg,abs_of_nonneg (tsum_nonneg (fun _ => digit_nonneg _ _))]
  exact (le_div_iff₀ (den_pos _)).mp (Real.tsum_le_of_sum_range_le
    (fun _ => digit_nonneg _ _) (partial_tail _ _))

theorem trunc_abs (i : Fin N) (m : ℕ) : |trunc m i| ≤ 1 := by
  have hn : 0 ≤ trunc m i := Finset.sum_nonneg (fun _ _ => digit_nonneg _ _)
  rw [abs_of_nonneg hn]
  apply (partial_tail i 0 m).trans
  rw [div_le_one (den_pos _)]
  exact_mod_cast den_two _

theorem trunc_integral (i : Fin N) (m : ℕ) : ∃ z : ℤ, (den m : ℝ) * trunc m i = z := by
  induction m with
  | zero => exact ⟨0,by simp [trunc]⟩
  | succ m ih =>
    obtain ⟨z,hz⟩ := ih
    have hu : trunc (m+1) i = trunc m i + digit i m := Finset.sum_range_succ _ _
    have hstep : (den (m+1) : ℝ) * trunc m i = ((den m : ℝ)^(m+1))*z := by
      rw [den,Nat.cast_pow,pow_succ,mul_assoc,hz]
    rw [hu,mul_add,hstep]
    unfold digit
    split
    · refine ⟨(den m : ℤ)^(m+1)*z+1,?_⟩
      rw [mul_div_cancel₀ _ (den_pos _).ne']
      push_cast
      rfl
    · refine ⟨(den m : ℤ)^(m+1)*z,?_⟩
      simp

end FR11.Hopf.Digits
