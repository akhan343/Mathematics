module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-! The linear angle test for disjoint missing pairs at opposite labels.
The reduction to this arithmetic test is a separate geometric argument. -/
noncomputable section
namespace RA18.Opposite

def same (x y : ℝ) := x = y ∨ x = -y
def crossed (c x y : ℝ) :=
  x + y = 2*c ∨ x + y = -(2*c) ∨ x - y = 2*c ∨ x - y = -(2*c)
def farther (x y : ℝ) := (x > y ∧ y > 0) ∨ (x < y ∧ y < 0)

set_option maxHeartbeats 30000000 in
theorem disjoint {c a b d e f g h i : ℝ}
    (ha : -c < a ∧ a < c) (hb : -c < b ∧ b < c)
    (hd : -c < d ∧ d < c) (he : -c < e ∧ e < c)
    (hf : -c < f ∧ f < c) (hg : -c < g ∧ g < c)
    (hh : -c < h ∧ h < c) (hi : -c < i ∧ i < c)
    (s₁ : same (a+d) (f+h)) (s₂ : same (b+e) (g+i))
    (r₁ : crossed c (a+e) (f-i)) (r₂ : crossed c (b+d) (g-h))
    (p : farther (a-b) (f-g)) (q : farther (h+i) (d+e)) :
    0 ≤ ((a-b)*(d-e))*((f+g)*(h+i)) := by
  by_contra! hn
  have hp : (a-b) * (h+i) * ((d-e)*(f+g)) < 0 := by
    convert hn using 1
    ring
  clear hn
  rcases p with ⟨p₁,p₂⟩|⟨p₁,p₂⟩ <;> rcases q with ⟨q₁,q₂⟩|⟨q₁,q₂⟩
  all_goals
    first
    | have hj := neg_of_mul_neg_right hp
        (show 0 ≤ (a-b)*(h+i) by
          first
          | exact mul_nonneg (by linarith only [p₁,p₂]) (by linarith only [q₁,q₂])
          | exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [p₁,p₂]) (by linarith only [q₁,q₂]))
      clear hp
      have hs := mul_neg_iff.mp hj
      clear hj
    | have ht : (a-b)*(h+i) < 0 := by
          first
          | exact mul_neg_of_pos_of_neg (by linarith only [p₁,p₂]) (by linarith only [q₁,q₂])
          | exact mul_neg_of_neg_of_pos (by linarith only [p₁,p₂]) (by linarith only [q₁,q₂])
      have hj : 0 < (d-e)*(f+g) := by
        rcases mul_neg_iff.mp hp with hr|hr
        · exact (not_lt_of_ge ht.le hr.1).elim
        · exact hr.2
      clear hp ht
      have hs := mul_pos_iff.mp hj
      clear hj
  all_goals
    rcases hs with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases s₁ with s|s <;> rcases s₂ with t|t <;>
      rcases r₁ with u|u|u|u <;> rcases r₂ with v|v|v|v <;>
      linarith

#print axioms disjoint
end RA18.Opposite
