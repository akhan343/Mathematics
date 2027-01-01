module

public import MF31.Four
public import MF31.Small
public import MF31.TwoDelete
public import MF31.Dsmall
public import MF31.Obstruction
public import MF31.Sharp
public import MF31.Mixtures
public import MF31.Hessenberg

public import MF31.ThroughSix
public import MF31.AngleGap
public import MF31.RowExample
public import MF31.TwoRows
public import MF31.TwoIncreasing
public import MF31.Derivative
public import MF31.CountRow
public import MF31.RankThree
public import MF31.Transform
public import MF31.PairPeel
public import MF31.AngularSharp
public import MF31.FiveGap
public import MF31.FivePairs
public import MF31.FiveBlock
public import MF31.Reduction
public import MF31.Shift
public import MF31.Mixed
public import MF31.CircCert
public import MF31.Seven
public import MF31.CubicSector
public import MF31.SymmetryFamily
public import MF31.ComplexQ
public import MF31.SevenRepeated
public import MF31.ConditionalTrace
public import MF31.EvenConditional
public import MF31.RankOnePair
public import MF31.SevenTrace
public import MF31.SevenCubic
public import MF31.Correction
public import MF31.EightAlgebra
public import MF31.Support
public import MF31.SevenCover
public import MF31.SevenBalance

@[expose] public section

namespace MF31

/-- The original assertion for every positive order through four. -/
theorem stability_through_four (n : ℕ) (hn : n ≤ 4) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IsP2 A) : Stable A := by
  rcases hn.eq_or_lt with e | e
  · subst n; exact stability_four A h
  · exact small n (Nat.le_of_lt_succ e) A h

/-- Independent quintic argument for the spectral reduction. -/
theorem five_by_cubic (A : Matrix (Fin 5) (Fin 5) ℝ) (h : IsP2 A) : Stable A := by
  by_contra hu
  obtain ⟨x,y,S,T,U,B,hx,hy,hst,hts,he,hb⟩ := Five.block_form A h hu
  obtain ⟨_,hw⟩ := Cube.witness_of_block A h x y hx hy S T U B hst hts he hb
  exact Cube.no_witness hw

end MF31

#print axioms MF31.stability_four
#print axioms MF31.stability_through_four

#print axioms MF31.stability_through_six
#print axioms MF31.five_by_cubic
