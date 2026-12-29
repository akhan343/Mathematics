module
public import TR31.Endpoints
public import TR31.FourBlockStep
public import TR31.ForestRules
public import TR31.Large
public import TR31.Exceptions

/-!
# Assembly of the classification

The fields separate compilation of unrelated certificate families. The
final theorem in Resolution supplies every field by a closed proof.
-/

@[expose] public section
namespace TR31
open Forest

structure Pieces : Prop where
  cubes : ∀ n s, 6 ≤ n → secantDim 3 n s = predictedDim 3 n s
  direct : (∀ n s, 10 ≤ n → secantDim 3 n s = expectedDim 3 n s) →
    ∀ p N s, 4 ≤ p → p ≤ 8 → 2*p ≤ N → 9 ≤ N →
      N ≤ (if p=4 then 26 else if p=5 then 20 else if p=6 then 18 else 17) →
      secantDim p N s = expectedDim p N s
  middle4 : Forest.Quartic.Span 27 235
  late4 : Forest.Quartic.Inputs → ∀ N s, 235 ≤ N → N ≤ 494 →
    secantDim 4 N s = expectedDim 4 N s
  tail4 : ∀ N s, 495 ≤ N → secantDim 4 N s = expectedDim 4 N s
  middle5 : Rules → Extra Node.promoteCheck → Prior 5 21 → Prior 4 81 →
    ∀ N s, 21 ≤ N → N ≤ 81 → secantDim 5 N s = expectedDim 5 N s
  tail5 : ∀ N s, 82 ≤ N → secantDim 5 N s = expectedDim 5 N s
  high : Rules → ∀ p N s, 6 ≤ p → 2*p ≤ N → N < Large.cutoff p →
    (s=criticalLow p N ∨ s=criticalHigh p N) →
    (decide ((p=6 ∧ N≤18) ∨ (p=7 ∨ p=8) ∧ N≤17) = false) →
    Goal p N s

namespace Pieces
variable (c : Pieces)
include c

theorem three (n s : ℕ) (hn : 10 ≤ n) : secantDim 3 n s = expectedDim 3 n s := by
  rw [c.cubes n s (by omega)]
  unfold predictedDim
  split <;> first | rfl | omega

theorem inputs : Forest.Quartic.Inputs :=
  ⟨rules,fun n s hn => c.three n s (by omega),⟨fun hs hc ht => FourBlock.run hs hc ht⟩⟩

theorem prior4 : Prior 4 235 := by
  apply c.middle4 c.inputs
  intro a n ha hb hn hd ht t
  rcases (show a=3 ∨ a=4 by omega) with rfl|rfl
  · exact c.three n t hd
  · exact c.direct c.three 4 n t (by decide) (by decide) hn (by omega) (by simp; omega)

theorem four (N s : ℕ) (hn : 9 ≤ N) : secantDim 4 N s = expectedDim 4 N s := by
  by_cases hm : N=9
  · subst N
    exact c.direct c.three 4 9 s (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases hl : N<235
  · exact c.prior4 4 N (by decide) le_rfl (by omega) (by omega) hl s
  by_cases hu : N≤494
  · exact c.late4 c.inputs N s (by omega) hu
  exact c.tail4 N s (by omega)

theorem prior5 : Prior 5 21 := by
  intro a n ha hb hn hd ht t
  by_cases h : a=3
  · subst a
    exact c.three n t hd
  exact c.direct c.three a n t (by omega) (by omega) hn (by omega) (by split_ifs <;> omega)

theorem five (N s : ℕ) (hn : 10 ≤ N) : secantDim 5 N s = expectedDim 5 N s := by
  by_cases hl : N<21
  · exact c.prior5 5 N (by decide) le_rfl (by omega) hn hl s
  by_cases hu : N≤81
  · exact c.middle5 rules extra c.prior5
      (fun a n ha hb hm hd hh => c.prior4 a n ha hb hm hd (by omega)) N s (by omega) hu
  exact c.tail5 N s (by omega)

theorem six (p N s : ℕ) (hp : 6 ≤ p) (hn : 2*p ≤ N) :
    secantDim p N s = expectedDim p N s := by
  by_cases h : Large.cutoff p ≤ N
  · exact Large.of_cutoff p N s hp hn h
  by_cases hl : (p=6 ∧ N≤18) ∨ (p=7 ∨ p=8) ∧ N≤17
  · exact c.direct c.three p N s (by omega) (by omega) hn (by omega) (by split_ifs <;> omega)
  have g := c.high rules p N (criticalLow p N) hp hn (by omega) (.inl rfl) (by simp [hl])
  have j := c.high rules p N (criticalHigh p N) hp hn (by omega) (.inr rfl) (by simp [hl])
  exact all_of_goal (by omega) (by omega) g j s

theorem all : FourExceptionConjecture := by
  intro p N s hp hn _
  by_cases h : p=3
  · subst p
    exact c.cubes N s hn
  by_cases small : N≤8
  · obtain rfl : p=4 := by omega
    obtain rfl : N=8 := by omega
    exact small_quartic s
  have e : predictedDim p N s = expectedDim p N s := by
    unfold predictedDim
    split <;> first | rfl | omega
  rw [e]
  rcases (show p=4 ∨ p=5 ∨ 6≤p by omega) with rfl|rfl|h'
  · exact c.four N s (by omega)
  · exact c.five N s (by omega)
  · exact c.six p N s h' hn

#print axioms all
end Pieces
end TR31
