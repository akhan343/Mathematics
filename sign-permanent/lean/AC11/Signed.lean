module
public import AC11.Threshold
/-! Pair obstruction up to row signs, and its specialization to the table. -/
@[expose] public section
namespace AC11
open Finset Equiv
noncomputable section
variable {n : ℕ}

def orient (A : Mat n) (s : Fin n → ℤ) : Mat n := Matrix.of fun i j => s i * A i j

theorem per_orient (A : Mat n) (s : Fin n → ℤ) :
    per (orient A s) = (∏ i, s i) * per A := by
  simp only [per,orient,Matrix.of_apply,prod_mul_distrib,mul_sum]

theorem reduce_signs {A : Mat n} (ha : Sign A) (hs : |per A| = q n)
    {τ : Perm (Fin n)} (ht : Function.Involutive τ)
    {s : Fin n → ℤ} (hu : ∀ i, s i = 1 ∨ s i = -1) (hp : paired (orient A s) τ) :
    need n ≤ (fixed τ).card := by
  apply (pairing_criterion ht).mp
  have hsg : Sign (orient A s) := by
    intro i j
    rcases hu i with h|h <;> rcases ha i j with g|g <;> simp [orient,h,g]
  refine ⟨orient A s,hsg,?_,hp⟩
  have hm : (∏ i, s i) * (∏ i, s i) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro i _
    rcases hu i with h|h <;> simp [h]
  intro hd
  rw [per_orient] at hd
  have hh := dvd_mul_of_dvd_right hd (∏ i, s i)
  rw [← mul_assoc,hm,one_mul] at hh
  have he : 2*q n ∣ q n := by
    rcases (abs_eq (q_pos n).le).mp hs with h | h <;> simpa [h] using hh
  have hl := Int.le_of_dvd (q_pos n) he
  have := q_pos n
  omega

theorem table_need {n : ℕ} (hl : 31 ≤ n) (hr : n ≤ 40) : need n = n-31 := by
  have h : ∀ i : Fin 10, ∀ j : Fin 10, j.val < i.val →
      pop (31+i.val-j.val) ≠ level (31+i.val) := by decide +kernel
  have hh : level n = 5 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by norm_num; omega) (by norm_num; omega)
  have hz : need n ≤ n-31 := need_le (by
    rw [hh,show n-(n-31) = 31 by omega]
    decide +kernel)
  by_contra! hn
  have he := h ⟨n-31,by omega⟩ ⟨need n,by omega⟩ (by simp; omega)
  simp only [show 31+(n-31) = n by omega] at he
  exact he (need_eq n)

theorem table_limit {A : Mat n} (hl : 31 ≤ n) (hr : n ≤ 40)
    (ha : Sign A) (hs : |per A| = q n)
    {τ : Perm (Fin n)} (ht : Function.Involutive τ)
    {s : Fin n → ℤ} (hu : ∀ i, s i = 1 ∨ s i = -1) (hp : paired (orient A s) τ)
    {p : ℕ} (hc : 2*p + (fixed τ).card = n) : p ≤ 15 := by
  have h := reduce_signs ha hs ht hu hp
  rw [table_need hl hr] at h
  omega

end
end AC11
