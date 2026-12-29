import TR31.CubeAnchorOne
import TR31.CubeAnchorTag
import TR31.CubeEndpoint
import TR31.CubeEndpointOne

/- Run with lake env lean code/AnchorAudit.lean from the project root. -/
namespace TR31.CubeAnchor

#print W
#print ColOK
#print entry
#print Bases
#print WordOK
#check of_raw
#print axioms of_raw
#check glue
#print axioms glue
#check glue_first
#print axioms glue_first
#check glue_tag
#print axioms glue_tag
#check verified
#print axioms verified
#check square_trace
#print axioms square_trace
#check One.transfer_two
#print axioms One.transfer_two
#check One.anchor
#print axioms One.anchor
#print Curve.Holds
#print Curve.endpoint
#print Curve.One.endpoint
#check Curve.endpoints
#print axioms Curve.endpoints
#check Curve.One.endpoints
#print axioms Curve.One.endpoints

/-- Supplying the checked trace leaves exactly the one-block progressions. -/
example (k : ℕ) (hk : 4 ≤ k)
    (hb : ∀ j, Curve.j0 k ≤ j → j < Curve.j0 k + 9*k → ∀ hi t,
      (Curve.endpoint k j hi).Holds k t) (j : ℕ) (hj : Curve.j0 k ≤ j) (s : ℕ) :
    secantDim 3 (9*j+5+k) s = expectedDim 3 (9*j+5+k) s :=
  Curve.endpoints verified k hk hb j hj s

example (k : ℕ) (hk : 4 ≤ k)
    (hb : ∀ j, 1 ≤ j → j < 1 + 9*k → ∀ hi t,
      (Curve.One.endpoint k j hi).Holds k t) (j : ℕ) (hj : 1 ≤ j) (s : ℕ) :
    secantDim 3 (9*j+1+k) s = expectedDim 3 (9*j+1+k) s :=
  Curve.One.endpoints One.anchor k hk hb j hj s

end TR31.CubeAnchor
