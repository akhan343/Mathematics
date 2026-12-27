module
public import KhanSieve.Main

/-!
# Growth at the first degree strictly above the quadratic target

This adapts the Xu–Wang KhanSieve growth argument to seven or eight
products before the last one. Replacing n²+n by n²+n+1 buys one bit
in the exponent, so the existing four-pivot transition lemmas apply.
-/
@[expose] public section
namespace MultiplicationBudget.Low
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds KhanSieve
noncomputable section
variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ} {q : Four} {p : Move}

def narrow (n k e x : ℕ) :=
  x^2 * 2^(n+1+e) ≤ (n^2+n+1)^2 * 2^(2*k)

instance (n k e x : ℕ) : Decidable (narrow n k e x) := by unfold narrow; infer_instance

lemma narrow.mono (h : narrow n k e x) (ht : t ≤ e) : narrow n k t x :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) (Nat.add_le_add_left ht _))).trans h

lemma narrow.wide (h : narrow n k e x) (hn : 7 ≤ n) (hm : n ≤ 8) : window n k e x := by
  unfold narrow at h
  have he : (n^2+n+1)^2 ≤ 2*(n^2+n)^2 := by interval_cases n <;> decide
  rw [show n+1+e=n+e+1 by omega,pow_succ 2 (n+e)] at h
  unfold window
  linarith only [h,Nat.mul_le_mul_right (2^(2*k)) he]

lemma narrow.back (tr : Track D k e) (ok : Choice D a b z)
    (h : ∀ j ∈ insert z D, narrow n (k+1) (e+fee D k a b z) j)
    (hx : x ∈ D) : narrow n k e x := by
  have hy : max x z ∈ insert z D := by
    cases max_choice x z with
    | inl he => rw [he]; exact Finset.mem_insert_of_mem hx
    | inr he => rw [he]; exact Finset.mem_insert_self ..
  have ht := h _ hy
  unfold narrow at ht ⊢
  rw [←Nat.add_assoc,pow_add 2 (n+1+e),Nat.mul_add,Nat.mul_one,pow_add 2 (2*k)] at ht
  have hh := step_square tr ok hx (le_max_left x z) (le_max_right x z)
  linarith only [ht,Nat.mul_le_mul_right (2^(n+1+e)) hh]

lemma fee_cap (tr : Track D k e) (hk : 3 ≤ k) (hn : 7 ≤ n) (hm : n ≤ 8)
    (h : ∀ j ∈ D, narrow n (k+1) (e+t) j) : t ≤ 3 := by
  obtain ⟨j,hj,he⟩ := square_floor tr hk
  have ht := h j hj
  unfold narrow at ht
  have ha : 2^(n+1+t) ≤ (n^2+n+1)^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 2^(2*k+2))
    rw [show n+1+(e+t)=n+1+t+e by omega,pow_add 2 _ e, Nat.mul_add,Nat.mul_one] at ht
    linarith only [ht,Nat.mul_le_mul_left (2^(n+1+t)) he]
  have hb : (n^2+n+1)^2 < 2^(n+5) := by interval_cases n <;> decide
  by_contra! bad
  exact (ha.trans_lt hb).not_ge (Nat.pow_le_pow_right (by decide) (by omega))

/-- Control a pivot at the last full prefix with t excess degrees. -/
lemma pay_excess (tr : Track D n e) (last : Last D n e r a b z)
    (hn : 7 ≤ n) (hr : r = n^2+n+t) (hu : u ∈ D) :
    u^2 * 2^(e+t) ≤ r^2 * 2^n := by
  obtain ⟨x,y,hx,_⟩ := tr.good (by omega) (by nlinarith : 8 ≤ r)
  have h₀ := hx.strict
  have h₁ := hx.twice
  have h₂ := hx.small
  have hs := spread tr (r := r) (x := x) (by omega) hx.max _ hu
  have hh := Nat.pow_le_pow_left hs 2
  rw [mul_pow,←pow_mul] at hh
  have h := last.major
  obtain ⟨lo,mid,high⟩ := hx.extras last.operand
  calc
    _ ≤ x^2 * 2^(rank D r*2+(e+t)) := by
      rw [pow_add 2 _ (e+t),←Nat.mul_assoc,mul_comm (x^2)]
      exact Nat.mul_le_mul_right _ hh
    _ ≤ _ := by
      rcases lt_or_ge r (x+y) with small|large
      · have := high small
        exact Nat.mul_le_mul (Nat.pow_le_pow_left h₂ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      rcases lt_or_ge r (2*x) with small|large'
      · have := mid small
        have hx' := Nat.pow_le_pow_left (show 3*x ≤ 2*r by omega) 2
        apply (Nat.mul_le_mul_left (x^2) (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show rank D r*2+(e+t) ≤ n+1 by omega))).trans
        rw [pow_succ 2 n]
        linarith only [Nat.mul_le_mul_right (2^n) hx',Nat.zero_le (x^2*2^n)]
      apply (Nat.mul_le_mul_left (x^2) (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show rank D r*2+(e+t) ≤ n+2 by omega))).trans
      rw [pow_add]
      linarith only [Nat.mul_le_mul_right (2^n) (Nat.pow_le_pow_left large' 2)]

lemma terminal_narrow (tr : Track D n e) (last : Last D n e r a b z)
    (hn : 7 ≤ n) (hr : n^2+n+1 ≤ r) : ∀ u ∈ D, narrow n n e u := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hr
  intro u hu
  have hs := pay_excess tr last hn (t := 1+t) (by omega) hu
  have hd := quadratic_price (show 3 ≤ n^2+n+1 by omega) t
  unfold narrow
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2^t)
  rw [two_mul,pow_add 2 n n,pow_add 2 (n+1) e,pow_succ 2 n]
  rw [pow_add 2 _ (1+t),pow_add 2 1 t] at hs
  linarith only [Nat.mul_le_mul_right (2^n) hs,Nat.mul_le_mul_right (2^n*2^n) hd]

lemma terminal_cap (tr : Track D n e) (last : Last D n e r a b z)
    (hn : 7 ≤ n) (hm : n ≤ 8) (hr : r = n^2+n+t) (ht : 1 ≤ t) :
    rank D b ≤ 3 ∧ t ≤ 2 := by
  obtain ⟨u,hu,he⟩ := square_floor tr (by omega)
  have hx := pay_excess tr last hn hr hu
  have hsmall : (n^2+n+3)^2 < 2^(n+5) := by interval_cases n <;> decide
  have ht' : t ≤ 2 := by
    by_contra! bad
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ t by omega)
    have hp := quadratic_price (show 3 ≤ n^2+n+3 by omega) j
    have hl := hp.trans_lt (Nat.mul_lt_mul_of_pos_right hsmall (by positivity))
    rw [← Nat.add_assoc (n^2+n)] at hr
    rw [←hr] at hl
    have hh := hx.trans_lt (Nat.mul_lt_mul_of_pos_right hl (by positivity))
    rw [pow_add 2 _ (3+j)] at hh
    rw [show 2^(n+5)*2^j*2^n=2^(2*n+2)*2^(3+j) by
      simp only [←pow_add];congr 1;omega] at hh
    exact hh.not_ge (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ he)
  have hl : r^2 < 2^(n+5) :=
    (Nat.pow_le_pow_left (show r ≤ n^2+n+3 by omega) 2).trans_lt hsmall
  have hu' := spread tr (r:=r) (x:=r) (by omega) (fun _ _ h => h) _ hu
  have hs : 2^(2*n+2) < 2^(rank D r * 2 + (n+5) + e) := by
    rw [pow_add 2 _ e,pow_add 2 _ (n+5),pow_mul]
    apply he.trans_lt
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    apply (Nat.pow_le_pow_left hu' 2).trans_lt
    rw [mul_pow]
    exact Nat.mul_lt_mul_of_pos_left hl (by positivity)
  have h₁ := last.total
  have h₂ := fee_lower D n a b z
  have h₃ := rank_le (D := D) last.operand
  have h₄ : 2*n+2 < rank D r * 2 + (n+5) + e := by
    by_contra! bad
    exact hs.not_ge (Nat.pow_le_pow_right (by decide) bad)
  omega

end
end MultiplicationBudget.Low
