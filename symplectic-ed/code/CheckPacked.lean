import SP03.SymHiddenMinors
import SP03.PackedNats
import SP03.SymAffineHighLoad

/-! Boundary tests for the certificate notation. Run this file outside
the proof imports. All the equalities below reduce in the kernel. -/
namespace SP03.CertificateTests

-- A partial last block, a single block, and a nonzero left endpoint.
check_between split [7:21:3] (fun i => decide (7 ≤ i ∧ i < 21))
check_between single [8:9:4] (fun i => decide (i = 8))

example : SymHidden.between 7 21 (fun i => decide (7 ≤ i ∧ i < 21)) := split
example : SymHidden.between 8 9 (fun i => decide (i = 8)) := single

-- Low digit first. A literal 1, two zeros, then the maximum coefficient.
example : denseWord 10 "101POO" = 1 + (1023 <<< 30) := by decide +kernel
-- OZ denotes 352 zeros. An additional 0P encodes the 353rd.
example : denseRows 28 ["OZ0P10", "00"] = #[(1 <<< (353*28)), 0] := by decide +kernel

-- One 84-byte record. The second and last sextets are both 1.
example : dyadicRows ["ABAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB"] = [(1 <<< 660) + 1] :=
  by decide +kernel

end SP03.CertificateTests
