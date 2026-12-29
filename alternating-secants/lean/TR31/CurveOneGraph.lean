module
public import TR31.CurveGraph
public import TR31.CubeEndpointOne

/-! The second anchor covers ordinary dimensions congruent to 5,6,7,8
modulo nine. Both families use the same edge and graph soundness proof. -/
@[expose] public section
namespace TR31.CubeAnchor.Curve.One
open TR31.Small (allN allN_iff)

def testEndpoint (T : ℕ → Link) (I : ℕ → Bool → ℕ) (k n j : ℕ) (hi : Bool) : Bool :=
  decide (I j hi < n) && decide ((T (I j hi)).target = endpoint k (j+1) hi)

def testAll (T : ℕ → Link) (I : ℕ → Bool → ℕ) (k n : ℕ) : Bool :=
  allN (fun j => testEndpoint T I k n j false && testEndpoint T I k n j true) (9*k)

theorem graph_endpoints {C : Catalog} {T : ℕ → Link} {I : ℕ → Bool → ℕ} {k n : ℕ}
    (hk : 0 < k) (hC : ∀ a, (C a).checked) (test : allN (testLink C k n T) n)
    (he : testAll T I k n)
    (j : ℕ) (hj : 1 ≤ j) (hj' : j < 1 + 9*k) (hi : Bool) (t : ℕ) :
    (endpoint k j hi).Holds k t := by
  obtain ⟨l,rfl⟩ : ∃ l, j = l+1 := ⟨j-1,by omega⟩
  have hl : l < 9*k := by omega
  have a := (allN_iff _ _).mp he ⟨l,hl⟩
  have b : testEndpoint T I k n l hi := by
    cases hi
    · exact (Bool.and_eq_true_iff.mp a).1
    · exact (Bool.and_eq_true_iff.mp a).2
  simp only [testEndpoint,Bool.and_eq_true,decide_eq_true_eq] at b
  rw [← b.2]
  exact graph_holds hk hC test _ b.1 t

theorem graph_classification {C : Catalog} {T : ℕ → Link} {I : ℕ → Bool → ℕ} {k n : ℕ}
    (base : ∀ e t, W e 0 (9*t+1) (traceCounts (whole t) (4*t)) ((9*t+1).choose 3))
    (hk : 4 ≤ k) (hC : ∀ a, (C a).checked)
    (test : allN (testLink C k n T) n) (he : testAll T I k n)
    (j : ℕ) (hj : 1 ≤ j) (s : ℕ) :
    secantDim 3 (9*j+1+k) s = expectedDim 3 (9*j+1+k) s :=
  endpoints base k hk (graph_endpoints (by omega) hC test he) j hj s

end TR31.CubeAnchor.Curve.One
