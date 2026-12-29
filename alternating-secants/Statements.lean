import TR31

/-! Definitions and theorem types for semantic review. -/
open TR31

#print Rows
#print Wedge
#print Param
#print plucker
#print cone
#print coneSums
#print MvPolynomial.zariskiClosure
#print MvPolynomial.vanishingIdeal
#print secant
#print secantDim
#print ringKrullDim
#print expectedDim
#print predictedDim
#print FourExceptionConjecture
#print minorMatrix
#print pluckerSum
#print polynomialMap
#print jacobian
#print genericJacobian
#print tangentMatrix
#print secRank
#print wedgeTangent
#print zariskiTangent
#print criticalLow
#print criticalHigh

#check @plucker_wedge
#check @plucker_coneSums
#check @secant_eq_closure
#check @secantDim_eq_trdeg
#check @trdeg_eq_rank
#check @secantDim_eq_secRank
#check @secantDim_isGreatest
#check @jacobianAt_pluckerSum
#check @zariskiTangent_wedge
#check @zariskiTangent_wedge_finrank
#check @secRank_one
#check @secRank_le_expected
#check @secantDim_of_critical
#check @secantDim_eq_grid_max
#check @four_dimensions
#check @small_quartic
#check @small_cubic
#check @Large.of_ratio
#check @Large.from_seventeen
#check @Large.four
#check @Large.five
#print Pieces
#check @Pieces.all
#check @verified_pieces
#check @Cubic.all
#check @ordinary_quartic
#check @ordinary_quintic
#check @ordinary_high
#print TR31.four_exception
#check @defective_iff
#check @rank_formula
#print Integral.index
#print Integral.bound
#print Integral.modulus
#print Integral.entry
#print Integral.frames
#print Integral.minor
#print Integral.value
#print Integral.label
#print Integral.First
#check @integral_certificate

-- A second statement with the quantifiers, expected formula and exceptions inline.
example (p N s : ℕ) (hp : 3 ≤ p) (hn : 2*p ≤ N) (hs : 1 ≤ s) :
    secantDim p N s =
      ((if p=3 ∧ N=7 ∧ s=3 then 34
        else if p=4 ∧ N=8 ∧ s=3 then 50
        else if p=4 ∧ N=8 ∧ s=4 then 64
        else if p=3 ∧ N=9 ∧ s=4 then 74
        else min (N.choose p) (s*(p*(N-p)+1)) : ℕ) : WithBot ℕ∞) := by
  rw [four_exception p N s hp hn hs]
  unfold predictedDim
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · split_ifs <;> first | rfl | grind
