module
public import SP03.SymSpectrumLaw
public import SP03.SymTracePlace
public import SP03.SymAdaptResult

/-! Unconditional moment law for normalized poles at the marked prime.
The separate projective and affine row tests do not enter this proof. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TracePole.Spectrum
open Matrix PrimeFiber PrimeLift
set_option maxHeartbeats 1300000
variable {p m : ℕ} [Fact p.Prime]

theorem law (two : (2:k p) ≠ 0) (D : Mat 4 (k p)) : Law D :=
  of_half two (Adapt.moments two) D

theorem marked_law : Law marked := by
  apply law
  rw [← map_ofNat (residueHom 1009) 2]
  exact ((Compressed.Residue.two_unit SymRank.eight).map _).ne_zero

#print axioms law
#print axioms marked_law
end SP03.SymmetricCut.Place.TracePole.Spectrum
end
