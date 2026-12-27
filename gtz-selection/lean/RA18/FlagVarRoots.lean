module
public import RA18.Cauchy
@[expose] public section
/-! Coefficient nonvanishing for polynomials whose roots are all
strictly above the real axis. -/
noncomputable section
open Polynomial Complex
namespace RA18.Volume.FlagVar

private theorem pole_pos (x : ℂ) (hx : x.im ≤ 0) (s : Multiset ℂ)
    (hp : ∀ z ∈ s, 0 < z.im) (hs : 0 < s.card) :
    0 < ((s.map (fun z => 1/(x-z))).sum).im := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | @cons a s ih =>
    have ha : 0 < a.im := hp _ (Multiset.mem_cons_self _ _)
    have hne : x-a ≠ 0 := by
      intro hz
      rw [sub_eq_zero.mp hz] at hx
      exact ha.not_ge hx
    have h : 0 < (1/(x-a)).im := by
      rw [one_div,inv_im]
      apply div_pos _ (normSq_pos.mpr hne)
      rw [sub_im]
      linarith
    rw [Multiset.map_cons,Multiset.sum_cons,add_im]
    rcases eq_or_ne s 0 with e|e
    · simpa [e] using h
    apply add_pos h
    exact ih (fun z hz => hp z (Multiset.mem_cons_of_mem hz))
      (Multiset.card_pos.mpr e)

theorem rooted_coeff (k : ℕ) (p : ℂ[X]) (hk : k ≤ p.natDegree)
    (hp : ∀ x : ℂ, x.im ≤ 0 → p.eval x ≠ 0) : p.coeff k ≠ 0 := by
  induction k generalizing p with
  | zero => simpa [coeff_zero_eq_eval_zero] using hp 0 (by simp)
  | succ k ih =>
    have hh : 0 < p.roots.card := by
      rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
      omega
    have hn : ∀ x : ℂ, x.im ≤ 0 → p.derivative.eval x ≠ 0 := by
      intro x hx
      rw [(IsAlgClosed.splits p).eval_derivative_eq_eval_mul_sum (hp _ hx)]
      apply mul_ne_zero (hp _ hx)
      have h := pole_pos x hx p.roots (fun z hz => by
        by_contra! he
        exact hp z he (Polynomial.isRoot_of_mem_roots hz)) hh
      exact fun e => by rw [e,zero_im] at h; exact lt_irrefl _ h
    have h := ih p.derivative (by rw [natDegree_derivative]; omega) hn
    rw [coeff_derivative] at h
    exact left_ne_zero_of_mul h

#print axioms rooted_coeff
end RA18.Volume.FlagVar
