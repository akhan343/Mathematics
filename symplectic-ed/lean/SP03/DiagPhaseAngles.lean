module
public import SP03.DiagPhaseTest

/-! Two distinct simple roots of the phase derivative in the quotient coordinate. They avoid every excluded denominator. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 2500000

open BoundaryRoute
namespace Data
variable {D : Data ℂ}

def p (D : Data ℂ) (u : ℂ) := u^2*D.quad.A + 2*u*D.quad.B + D.quad.C
def angle (D : Data ℂ) := BoundaryRoute.root D.quad.A D.quad.B D.quad.C
def value (D : Data ℂ) (u : ℂ) :=
  -2*(D.m.1+u*D.m.2)/(D.f.1+u*D.f.2) - (D.l.1+u*D.l.2)/(D.q.1+u*D.q.2)

theorem check (h : good D ≠ 0) :
    D.quad.A ≠ 0 ∧ D.quad.C ≠ 0 ∧ D.quad.A-2*D.quad.B+D.quad.C ≠ 0 ∧
    D.quad.B^2-D.quad.A*D.quad.C ≠ 0 ∧ avoid D.quad D.f ≠ 0 ∧
    avoid D.quad D.q ≠ 0 ∧ avoid D.quad D.m ≠ 0 := by
  simpa only [good, ne_eq,mul_eq_zero,not_or,and_assoc] using h

theorem inj (h : good D ≠ 0) : Function.Injective D.angle :=
  root_inj (check h).1 (check h).2.2.2.1

theorem roots (h : good D ≠ 0) (u : ℂ) : D.p u = 0 ↔ ∃ i, D.angle i=u :=
  root_iff (check h).1 u

theorem at_root (h : good D ≠ 0) (i : Bool) : D.p (D.angle i)=0 :=
  (roots h _).mpr ⟨i,rfl⟩

theorem simple (h : good D ≠ 0) {u : ℂ} (q : D.p u=0) :
    u*D.quad.A+D.quad.B ≠ 0 := by
  intro k
  apply (check h).2.2.2.1
  unfold p at q
  linear_combination (u*D.quad.A+D.quad.B)*k-D.quad.A*q

theorem away (h : good D ≠ 0) {u : ℂ} (q : D.p u=0) :
    u ≠ 0 ∧ -1-u ≠ 0 := by
  constructor
  · intro k
    subst u
    exact (check h).2.1 (by simpa [p] using q)
  · intro k
    rw [← sub_eq_zero.mp k,p] at q
    apply (check h).2.2.1
    linear_combination q

theorem off {u : ℂ} (q : D.p u=0) {f : Form ℂ} (k : avoid D.quad f ≠ 0) :
    f.1+u*f.2 ≠ 0 := by
  intro a
  apply k
  unfold avoid
  rw [show f.1 = -(u*f.2) from eq_neg_of_add_eq_zero_left a]
  unfold p at q
  apply mul_eq_zero_of_right
  linear_combination f.2^2*q

theorem regular (h : good D ≠ 0) {u : ℂ} (q : D.p u=0) :
    D.f.1+u*D.f.2≠0 ∧ D.q.1+u*D.q.2≠0 ∧ D.m.1+u*D.m.2≠0 := by
  obtain ⟨_,_,_,_,x,y,z⟩ := check h
  exact ⟨off q x,off q y,off q z⟩

theorem derivative (D : Data ℂ) {u : ℂ} (a : D.f.1+u*D.f.2 ≠ 0) (b : D.q.1+u*D.q.2 ≠ 0) :
    HasDerivAt D.value (-D.p u / ((D.f.1+u*D.f.2)^2*(D.q.1+u*D.q.2)^2)) u := by
  have j (f : Form ℂ) : HasDerivAt (fun v : ℂ => f.1+v*f.2) f.2 u := by
    simpa using ((hasDerivAt_id' u).mul_const f.2).const_add f.1
  have e := ((((j D.m).const_mul (-2)).div (j D.f) a).sub ((j D.l).div (j D.q) b))
  convert e using 1
  · rfl
  unfold p quad wedge
  field_simp
  ring

end Data

end SP03.Series.DiagPhase
end
