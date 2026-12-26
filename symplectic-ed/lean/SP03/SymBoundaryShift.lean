module
public import SP03.SymBoundaryPencil

/-! If all the representatives have the same first variable, a second
multiplication can be commuted past it. This propagates the pencil
annihilator to all pure powers, without assuming graded independence. -/
@[expose] public section
noncomputable section
namespace SP03.SymBoundary
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace Tail
variable {p : Bool} {m n d : ℕ} {u : ListOf m F} {v : ListOf n F}
abbrev space (p : Bool) (d : ℕ) {m : ℕ} (v : ListOf m F) := cover Marked.chart p d v
abbrev rel (p : Bool) (d : ℕ) := valid Marked.chart p d

def sends (i : Letter) (S T : Submodule F R) : Prop :=
  ∀ q ∈ S, X i * q ∈ T

theorem extend (i : Letter) {S : Submodule F R} (z : rel p (d+1) ≤ S)
    (e : ∀ j, X i * v j ∈ S) : sends i (space p d v) S := by
  have a : Submodule.span F (Set.range v) ≤ S.comap (LinearMap.mulLeft F (X i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact e j
  intro q h
  obtain ⟨x,hx,y,g,rfl⟩ := Submodule.mem_sup.mp h
  rw [mul_add]
  exact S.add_mem (a hx) (z (Steps.times g i))

def prefixed (u : ListOf m F) (v : ListOf n F) := ∀ j, ∃ k, v j = X 1 * u k

theorem propagate (s : prefixed u v) (i : Letter)
    (step : sends i (space p d u) (space p (d+1) v))
    {S : Submodule F R} (z : rel p (d+1+1) ≤ S)
    (one : sends 1 (space p (d+1) v) S) : sends i (space p (d+1) v) S := by
  apply extend i z
  intro j
  obtain ⟨k,e⟩ := s j
  rw [e,mul_left_comm]
  exact one _ (step _ (Submodule.mem_sup_left (Submodule.subset_span ⟨k,rfl⟩)))

theorem kill (s : prefixed u v) (i : Letter)
    (step : sends i (space p 9 u) (space p 10 v))
    (sq : ∀ j, X 1 * (X 1 * v j) ∈ rel p 12) :
    ∀ q ∈ space p 10 v, X i * (X i * q) ∈ rel p 12 := by
  let T (a : Letter) := (rel p 12).comap (LinearMap.mulLeft F (X a))
  have z (a : Letter) : rel p 11 ≤ T a := fun _ h => Steps.times h a
  have e : sends 1 (space p 10 v) (T 1) := extend 1 (z 1) sq
  have g := propagate s i step (z 1) e
  have k : sends 1 (space p 10 v) (T i) := by
    intro q h
    change X i * (X 1 * q) ∈ rel p 12
    rw [mul_left_comm]
    exact g q h
  exact propagate s i step (z i) k

theorem finish {k : ℕ} {w : ListOf k F}
    (ninth : ∀ i : Letter, (X i : R)^9 ∈ space p 9 u)
    (s : prefixed w u) (e : ∀ i, sends i (space p 8 w) (space p 9 u))
    (t : prefixed u v) (f : ∀ j, X 1 * u j ∈ space p 10 v)
    (sq : ∀ j, X 1 * (X 1 * v j) ∈ rel p 12) : Spans Marked.chart p := by
  have lift : sends 1 (space p 9 u) (space p 10 v) :=
    extend 1 (p:=p) (d:=9) le_sup_right f
  intro i
  have step := propagate s i (e i) (S:=space p 10 v) le_sup_right lift
  have h := kill t i step sq _ (step _ (ninth i))
  have a : (X i : R)^12 ∈ rel p 12 := by
    rw [pow_succ',pow_succ',pow_succ']
    exact h
  simpa using a 0 Fin.elim0 rfl

#print axioms finish
end Tail
end SP03.SymBoundary
end
