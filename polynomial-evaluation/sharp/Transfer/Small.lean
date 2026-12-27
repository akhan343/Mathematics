module
public import Transfer.SmallPair
public import Transfer.JacBridge

/-! Eight or nine products give degree at most m(m−1), with a
rational obstruction at every higher degree. -/
@[expose] public section
namespace MultiplicationBudget.Low
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds KhanSieve
noncomputable section
variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ} {q : Four}
variable {K : Type} [Field K] [CharZero K] {V : Space K} {p w f g F G : K[X]}
  {s : Finset K} {v₀ : Move}

/-- Normalize only the two final active products. The previous history
is retained, including every pivot created by a cancellation. -/
lemma last_two (hist : History b k V)
    (hf : f ∈ V) (hg : g ∈ V) (old : f*g ∉ V)
    (hF : F ∈ adjoin V (f*g)) (hG : G ∈ adjoin V (f*g))
    (fresh : F*G ∉ adjoin V (f*g))
    (hit : p ∈ adjoin (adjoin V (f*g)) (F*G)) (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val))
    (hn : 7 ≤ k+1) (hm : k+1 ≤ 8) (big : (k+1)^2+(k+1)+1 ≤ r) : False := by
  obtain ⟨u,v,hu,hv,ord,out,h₁⟩ := ordered_clean (unit_mem hist) hf hg old
  rw [h₁] at hF hG fresh hit
  obtain ⟨U,W,hU,hW,ord',out',h₂⟩ := ordered_clean (old_mem (unit_mem hist)) hF hG fresh
  rw [h₂] at hit
  exact clean_exclusion hist hu hv ord out hU hW ord' out' hit hd hi hn hm big

theorem no_independent (h : IndependentPoint b (k+1+1) r)
    (hn : 7 ≤ k+1) (hm : k+1 ≤ 8) (big : (k+1)^2+(k+1)+1 ≤ r) : False := by
  obtain ⟨K,_,_,p,j,V,hj,hist,hit,hd,hi⟩ := h.history
  have eq : j = k+1+1 := by
    by_contra bad
    have := Nat.pow_le_pow_left (show j ≤ k+1 by omega) 2
    have := (history_budget hist).upper hit hi
    omega
  subst j
  cases hist with
  | step prev hF hG _ fresh =>
    cases prev with
    | step old hf hg _ out =>
      exact last_two old hf hg out hF hG fresh hit hd hi hn hm big

end
end MultiplicationBudget.Low

namespace MF25
open MultiplicationBudget
variable {m r : ℕ}

theorem equation_eight_nine (hm : 8 ≤ m) (hn : m ≤ 9) (hr : m*(m-1) < r) :
    Obstruction m r := by
  rw [obstruction_iff_not_noIdentity]
  intro hy
  have hp := ReverseBounds.point_of_noIdentity hy
  match m with
  | 0 | 1 => omega
  | k+2 =>
    apply Low.no_independent hp (by omega) (by omega)
    rw [show (k+2)*(k+2-1) = (k+1)^2+(k+1) by
      rw [show k+2-1=k+1 by omega];ring] at hr
    omega

theorem algebraic_upper_eight_nine (hm : 8 ≤ m) (hn : m ≤ 9) :
    algebraicD m ≤ m*(m-1) :=
  le_of_not_gt fun hr => (algebraicD_maximum m).1 (equation_eight_nine hm hn hr)

theorem upper_eight_nine (hm : 8 ≤ m) (hn : m ≤ 9) : d m ≤ m*(m-1) :=
  (d_le_algebraicD m).trans (algebraic_upper_eight_nine hm hn)

theorem upper_eight : d 8 ≤ 56 := upper_eight_nine (by decide) (by decide)

theorem upper_nine : d 9 ≤ 72 := upper_eight_nine (by decide) (by decide)

/-- Uniform obstruction above the original target from m = 8 onward. -/
theorem equation_from_eight (hm : 8 ≤ m) (hr : m*(m-1) < r) : Obstruction m r := by
  rcases lt_or_ge m 10 with small|big
  · exact equation_eight_nine hm (by omega) hr
  exact equation_ten big hr.le

theorem upper_from_eight (hm : 8 ≤ m) : d m ≤ m*(m-1) := by
  rcases lt_or_ge m 10 with small|big
  · exact upper_eight_nine hm (by omega)
  exact (upper_ten big).le

theorem separation_from_eight (hm : 8 ≤ m) (hr : m*(m-1) < r) :
    witness r (Fin.last r) ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ outputs m r,
      ε ≤ dist ((euclidean r).symm (witness r)) ((euclidean r).symm y) :=
  (equation_from_eight hm hr).separated

#print axioms MF25.equation_eight_nine
#print axioms MF25.algebraic_upper_eight_nine
#print axioms MF25.upper_eight
#print axioms MF25.upper_nine
#print axioms MF25.equation_from_eight
#print axioms MF25.upper_from_eight
#print axioms MF25.separation_from_eight
end MF25
