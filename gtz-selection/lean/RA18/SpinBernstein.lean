module
public import RA18.SpinGridHigh
public import RA18.SpinGridLow
@[expose] public section
/-! Complete disjunctive Bernstein tests for the harmonic estimate. -/
noncomputable section
namespace RA18.Fourth.Spin

theorem cube (x p l n z : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hl : 0 ≤ l) (hl' : l ≤ 1) (hn : 0 ≤ n) (hn' : n ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
  let L := 3*l
  let m := L*p
  let y := m*(1-x)/6
  let N := L^2+(6-L)*(L-m)*n
  let r := (2*z-1)*(x/6+6*y)/2
  Cases x y m L N r := by
  exact ⟨(data2 x p l hx hx' hp hp' hl hl').imp (Start.valid x p l n hn hn')
           (High.valid x p l n hn hn'),
         (data3 x p l hx hx' hp hp' hl hl').imp (Boost.valid x p l n hn hn')
           (Low.valid x p l z hz hz')⟩

#print axioms cube

end RA18.Fourth.Spin

