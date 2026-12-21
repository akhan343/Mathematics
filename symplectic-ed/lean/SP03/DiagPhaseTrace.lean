module
public import SP03.DiagPhaseCases

/-! Separation of trace angles from the poles of the rational phase and the initial equations in the divergent chart. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 2500000

variable {R S : Type} [CommRing R] [CommRing S]

def splitTest (D : Data R) := wedge D.m D.f * wedge D.m D.q * wedge D.f D.q

theorem map_split (φ : R →+* S) (D : Data R) :
    φ (splitTest D) = splitTest (castData φ D) := by
  simp [splitTest,castData,pairMap,wedge]

theorem sample_split : splitTest (data sample) ≠ 0 := by decide +kernel

open MvPolynomial in
theorem generic_split {d : I → ℂ} (a : AlgebraicIndependent ℚ d) : splitTest (data d) ≠ 0 := by
  have transfer {K : Type} [Field K] [Algebra ℚ K] (t : I → K) :
      aeval t (splitTest (data (X : I → MvPolynomial I ℚ))) = splitTest (data t) := by
    let φ := (aeval t : MvPolynomial I ℚ →ₐ[ℚ] K).toRingHom
    change φ _ = _
    rw [map_split,map_data,show φ ∘ X = t from by ext i; simp [φ]]
  intro z
  have q : splitTest (data (X : I → MvPolynomial I ℚ)) = 0 :=
    a (by rw [transfer d,z,map_zero])
  apply sample_split
  rw [← transfer sample,q,map_zero]

theorem trace_regular {D : Data ℂ} (g : good D ≠ 0) (h : splitTest D ≠ 0) :
    let u := D.exceptional
    D.f.1+u*D.f.2≠0 ∧ D.q.1+u*D.q.2≠0 ∧ deriv D.value u ≠ 0 := by
  have c (f : Form ℂ) (t : wedge D.m f ≠ 0) : f.1+D.exceptional*f.2 ≠ 0 := by
    intro k
    apply t
    unfold wedge
    linear_combination D.m.2*k - f.2*(Data.trace_zero g)
  simp only [splitTest,ne_eq,mul_eq_zero,not_or] at h
  have x := c D.f h.1.1
  have y := c D.q h.1.2
  refine ⟨x,y,?_⟩
  rw [(Data.derivative D x y).deriv]
  exact div_ne_zero (neg_ne_zero.mpr (Data.excl g)) (mul_ne_zero (pow_ne_zero _ x) (pow_ne_zero _ y))

/-- Three angular equations and the fixed-data radial equation after the weight substitution. -/
def TraceSystem (h b l c a w r z v : ℂ) : Prop :=
  b+l*w*z=0 ∧ h+r*l*z=0 ∧ r*l*w+2*c*z=0 ∧
    h*w+r*(b+l*w*z)+c*z^2+3*v*a=0

theorem trace_start {h b l c a : ℂ} (H : h ≠ 0) (B : b ≠ 0) (L : l ≠ 0)
    (C : c ≠ 0) (A : a ≠ 0) :
    ∃ w r z v : ℂ, TraceSystem h b l c a w r z v ∧ z ≠ 0 ∧ v ≠ 0 := by
  obtain ⟨z,u⟩ := IsAlgClosed.exists_pow_nat_eq (-h*b/(2*c*l)) (n:=3) (by decide)
  have Z : z ≠ 0 := by
    intro k
    have n : -h*b/(2*c*l) ≠ 0 := by simp [H,B,C,L]
    exact n (by rw [← u,k]; norm_num)
  have t : 2*c*l*z^3= -h*b := by rw [u]; field_simp
  refine ⟨-b/(l*z),-h/(l*z),z,-c*z^2/a,⟨?_,?_,?_,?_⟩,Z,?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp
    linear_combination t
  · field_simp
    linear_combination -t
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr C) (pow_ne_zero _ Z)) A

/-- The linearization has trivial kernel, with variables ordered w,r,z,v. -/
theorem trace_simple {h b l c a w r z v : ℂ} (L : l ≠ 0) (C : c ≠ 0) (A : a ≠ 0)
    (t : TraceSystem h b l c a w r z v) (Z : z ≠ 0)
    (x y u k : ℂ) (p : l*x*z+l*w*u=0) (q : y*l*z+r*l*u=0)
    (s : y*l*w+r*l*x+2*c*u=0) (m : 3*k*a=0) :
    x=0 ∧ y=0 ∧ u=0 ∧ k=0 := by
  have b' : 6*c*z*u=0 := by
    linear_combination z*s - r*p - w*q + 2*u*t.2.2.1
  have U : u=0 := (mul_eq_zero.mp b').resolve_left (by simp [C,Z])
  subst u
  simp [L,Z] at p q
  simpa [p,q,A] using m

end SP03.Series.DiagPhase
end
