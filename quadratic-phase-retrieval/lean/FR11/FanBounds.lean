module
public import FR11.FanTable

/-!
# The two obstructions on a power-of-two diagonal

In the second case an extra coordinate in the domain fills the product
cycle in one variable, forcing the signed diagonal counts to agree.
-/
@[expose] public section
noncomputable section
namespace FR11.Fan
variable {X : Type} [AddCommGroup X] {R : X → X → Prop} {m k : ℕ}

namespace Labels
variable (L : Labels R k) (A : Caps R m)

include L A in
theorem lower (i : ℕ) (hi : parity (i+1) = 1) (hm : i < m)
    (hodd : (((i+(i+1)).choose i : ℕ) : ZMod 2) = 1) :
    2*(i+1)+1 ≤ k := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := L.saturated (A.fine _ hm) (A.fine _ hm)
    (d := i+1+(i+1)) (by omega) (parity (i+1))
  exact L.nonzero A i hi hm hodd (h₁.trans h₂.symm)

include L A in
theorem lower_extra (hR : ∀ x y, R x y → R (-x) (-y))
    (i : ℕ) (hi : parity (i+1) = 1) (hm : i+1 < m)
    (hodd : (((i+(i+1)).choose i : ℕ) : ZMod 2) = 1) :
    2*(i+1)+2 ≤ k := by
  by_contra! h
  let r := i+1
  have h' : r < m := hm
  let c := cycle r (A.h r)
  have hc : Span (Clique R) c := cycle_span hR r (A.fine r h'.le)
  obtain ⟨h₁,h₂⟩ := L.saturated (A.fine _ h') hc
    (d := r+r+1) (by unfold r; omega) (-1)
  have he := L.step (A.fine _ h') hc (r+r) (-1)
  rw [L.D_eq,h₁,h₂,A.edge r h',show bd c = 0 from A.closed h'.le,
    neg_neg,map_zero,map_zero,mul_zero,mul_zero,add_zero,add_zero,L.P_cycle_sq _ _ _ hi] at he
  have hne := L.nonzero A i hi (by omega) hodd
  unfold p q block at hne
  rw [hi] at hne
  exact hne (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (by norm_num)))

end Labels

theorem choose_row_odd (r i : ℕ) :
    Nat.choose (2^r - 1) i % 2 = 1 ∨ 2^r ≤ i := by
  induction r generalizing i with
  | zero =>
    by_cases hi : i = 0
    · left; simp [hi]
    · right; simp; omega
  | succ r ih =>
    by_cases hi : 2^(r+1) ≤ i
    · exact Or.inr hi
    left
    have he := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 2^(r+1)-1) (k := i) (p := 2)
    have hp : 0 < 2^r := by positivity
    rw [pow_succ] at hi he
    have hv : (2^r * 2 - 1) % 2 = 1 := by omega
    have hq : (2^r * 2 - 1) / 2 = 2^r - 1 := by omega
    have ht : Nat.choose 1 (i % 2) = 1 := by
      rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h | h <;> simp [h]
    rw [hv,hq,ht,one_mul] at he
    unfold Nat.ModEq at he
    rw [pow_succ]
    exact he.trans ((ih (i/2)).resolve_right (by omega) : Nat.choose (2^r - 1) (i/2) % 2 = 1)

theorem power_of_two {n : ℕ} (e : ℕ) (h : n+1 = 2^(e+1)) :
    parity (n+1) = 1 ∧ (((n+(n+1)).choose n : ℕ) : ZMod 2) = 1 := by
  have h' : 2^(e+1+1) = (n+1)*2 := by rw [pow_succ _ (e+1),h]
  constructor
  · rw [h,pow_succ,Nat.mul_two,parity_add,parity_sq]
  · have h₁ := (choose_row_odd (e+1+1) n).resolve_right (by omega)
    rw [show 2^(e+1+1) - 1 = n+(n+1) by omega] at h₁
    rw [← ZMod.natCast_mod (n := 2), h₁, Nat.cast_one]

end FR11.Fan
