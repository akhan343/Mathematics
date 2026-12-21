module
public import SP03.DiagPoleMarked
public import SP03.BoundaryRouteQuadratic

/-! A generic polynomial certificate for the stationary angles on every eigenconic. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 2500000

abbrev I := Idx 4
variable {R S : Type} [CommRing R] [CommRing S]

/-- A homogeneous quadratic A u² + 2 B u v + C v². -/
structure Quad (R : Type) where
  A : R
  B : R
  C : R

abbrev Form (R : Type) := R × R

def disc (p : Fin 4 → R) : Form R :=
  ((p 0-p 2)*(p 1-p 3), (p 0-p 1)*(p 2-p 3))

def mix (p q : Fin 4 → R) : Form R :=
  disc (p+q) - disc p - disc q

def wedge (m f : Form R) := m.2*f.1 - m.1*f.2

structure Data (R : Type) where
  f : Form R
  q : Form R
  m : Form R
  l : Form R

def data (d : I → R) : Data R :=
  let p := fun i => d (.inl i) * d (.inr i)
  let q := fun i => d (.inl i)^2 + d (.inr i)^2
  ⟨disc p,disc q,mix p q,mix q (fun i => (p i)^2)⟩

namespace Data
def quad (D : Data R) : Quad R :=
  let a := 2 * wedge D.m D.f
  let b := wedge D.l D.q
  ⟨a*D.q.2^2+b*D.f.2^2,a*D.q.1*D.q.2+b*D.f.1*D.f.2,a*D.q.1^2+b*D.f.1^2⟩
end Data

def avoid (H : Quad R) (f : Form R) :=
  f.1 * f.2 * (f.1-f.2) * (f.1^2*H.A - 2*f.1*f.2*H.B + f.2^2*H.C)

def good (D : Data R) :=
  let h := D.quad
  h.A * h.C * (h.A-2*h.B+h.C) * (h.B^2-h.A*h.C) *
    avoid h D.f * avoid h D.q * avoid h D.m

def pairMap (φ : R →+* S) (r : Form R) : Form S := (φ r.1,φ r.2)
def castData (φ : R →+* S) (D : Data R) : Data S :=
  ⟨pairMap φ D.f,pairMap φ D.q,pairMap φ D.m,pairMap φ D.l⟩

theorem map_data (φ : R →+* S) (d : I → R) : castData φ (data d) = data (φ ∘ d) := by
  simp [castData,data,mix,disc,pairMap]

theorem map_good (φ : R →+* S) (D : Data R) : φ (good D) = good (castData φ D) := by
  simp [good,Data.quad,castData,pairMap,avoid,wedge,map_ofNat]

def sample : I → ℚ := Sum.elim ![1,2,3,4] ![2,5,11,13]

theorem sample_nonzero : good (data sample) ≠ 0 := by decide +kernel

open MvPolynomial
theorem generic {d : I → ℂ} (a : AlgebraicIndependent ℚ d) : good (data d) ≠ 0 := by
  have transfer {K : Type} [Field K] [Algebra ℚ K] (t : I → K) :
      aeval t (good (data (X : I → MvPolynomial I ℚ))) = good (data t) := by
    let φ := (aeval t : MvPolynomial I ℚ →ₐ[ℚ] K).toRingHom
    change φ _ = _
    rw [map_good,map_data,show φ ∘ X = t from by ext i; simp [φ]]
  intro z
  have q : good (data (X : I → MvPolynomial I ℚ)) = 0 :=
    a (by rw [transfer d,z,map_zero])
  apply sample_nonzero
  rw [← transfer sample,q,map_zero]

end SP03.Series.DiagPhase
end
