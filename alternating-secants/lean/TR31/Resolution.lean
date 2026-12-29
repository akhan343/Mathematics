module
public import TR31.Assembly
public import TR31.DegreeThree
public import TR31.Direct
public import TR31.MiddleFour
public import TR31.Opening4
public import TR31.MiddleFive
public import TR31.ChainRange
public import TR31.High.Join

/-! All statements in this module are closed, including the certificate obligations. -/
@[expose] public section
namespace TR31

theorem verified_pieces : Pieces where
  cubes := Cubic.all
  direct := Direct.standard
  middle4 := Forest.Quartic.middle
  late4 := Opening4.all
  tail4 := Large.four_all
  middle5 := MiddleFive.all
  tail5 := Large.five_all
  high := Forest.High.cover

theorem ordinary_quartic (N s : ℕ) (hn : 9 ≤ N) :
    secantDim 4 N s = expectedDim 4 N s := verified_pieces.four N s hn

theorem ordinary_quintic (N s : ℕ) (hn : 10 ≤ N) :
    secantDim 5 N s = expectedDim 5 N s := verified_pieces.five N s hn

theorem ordinary_high (p N s : ℕ) (hp : 6 ≤ p) (hn : 2*p ≤ N) :
    secantDim p N s = expectedDim p N s := verified_pieces.six p N s hp hn

/-- Baur–Draisma–de Graaf, Conjecture 4.1, in vector and affine dimensions. -/
theorem four_exception : FourExceptionConjecture := verified_pieces.all

/-- The exceptional set stated independently of the case distinction
in the predicted-dimension function. -/
theorem defective_iff (p N s : ℕ) (hp : 3 ≤ p) (hn : 2*p ≤ N) (hs : 1 ≤ s) :
    secantDim p N s < (expectedDim p N s : WithBot ℕ∞) ↔
    (p=3 ∧ N=7 ∧ s=3) ∨ (p=4 ∧ N=8 ∧ s=3) ∨
    (p=4 ∧ N=8 ∧ s=4) ∨ (p=3 ∧ N=9 ∧ s=4) := by
  rw [four_exception p N s hp hn hs]
  have e : (predictedDim p N s : WithBot ℕ∞) < (expectedDim p N s : WithBot ℕ∞) ↔
      predictedDim p N s < expectedDim p N s := by norm_cast
  rw [e]
  unfold predictedDim
  split
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rename_i _ _ _ n₁ n₂ n₃ n₄
    simp only [lt_self_iff_false, false_iff]
    rintro (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
    · exact n₁ a b c
    · exact n₂ a b c
    · exact n₃ a b c
    · exact n₄ a b c

#print axioms verified_pieces
#print axioms ordinary_quartic
#print axioms ordinary_quintic
#print axioms ordinary_high
#print axioms four_exception
#print axioms defective_iff
end TR31
