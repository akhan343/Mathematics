module
public import SP03.TripleDistinguish
public import SP03.Dense0
public import SP03.Dense1
public import SP03.Dense2
public import SP03.Dense3

/-! Ordinary and twisted symmetry of a lifted point. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Dense
open Matrix PrimeLift PrimeFiber Matching

variable {R : Type} [CommRing R]
def reflect (t : Bool) (X : Mat 3 R) := if t then mirror Xᵀ else Xᵀ

theorem reflect_map {S : Type} [CommRing S] (f : R →+* S) (t : Bool) (X : Mat 3 R) :
    f.mapMatrix (reflect t X)=reflect t (f.mapMatrix X) := by
  cases t
  · rfl
  · exact mirror_map f Xᵀ

theorem symmetries {p : ℕ} [Fact p.Prime] {d : I → O p} (j : O p →+* ℂ)
    (inj : Function.Injective j) {X : Mat 3 (O p)} (e : eqs (diagonal d) X=0)
    (s : (jac ((red p).mapMatrix (diagonal d)) ((red p).mapMatrix X)).det ≠ 0)
    {b : Bool} (a : reflect b ((red p).mapMatrix X) = (red p).mapMatrix X) :
    reflect b (j.mapMatrix X)=j.mapMatrix X := by
  have k : eqs (j.mapMatrix (diagonal d)) (j.mapMatrix X)=0 := by rw [← eqs_map,e,map_zero]
  have c : critical (j.mapMatrix (diagonal d)) (j.mapMatrix X) :=
    (full_zero (flat (j.mapMatrix (diagonal d))) (flat (j.mapMatrix X))).mp (congrArg flat k)
  have y := Series.transpose_branch c
  have v : (j.mapMatrix (diagonal d))ᵀ=j.mapMatrix (diagonal d) := by
    change j.mapMatrix (diagonal d)ᵀ = _
    rw [diagonal_transpose]
  rw [v] at y
  have t : eqs (diagonal d) Xᵀ=0 := by
    apply Matrix.map_injective inj
    change j.mapMatrix (eqs (diagonal d) Xᵀ) = j.mapMatrix 0
    rw [eqs_map,map_zero]
    exact congrArg matrixOf ((full_zero (flat (j.mapMatrix (diagonal d))) (flat (j.mapMatrix Xᵀ))).mpr y)
  have u : eqs (diagonal d) (reflect b X)=0 := by
    cases b
    · exact t
    · exact mirror_eqs d t
  rw [← reflect_map,PrimeFiber.unique e u (by rw [reflect_map,a]) s]

def vals (t : Bool) := if t then data2 else data0
def points (t k : Bool) := if t then (if k then point3 else point2)
                            else (if k then point1 else point0)

theorem simple (t k : Bool) : Simple (diagonal (vals t)) (points t k) := by
  cases t <;> cases k
  · exact test0
  · exact test1
  · exact test2
  · exact test3

set_option maxHeartbeats 2000000 in
theorem shape (t k : Bool) :
    reflect t (points t k)=points t k ∧ (∀ j : Fin 2, points t k first (top j) ≠ 0) ∧
    points t k first (bot 0) ≠ 0 ∧ points t k first (top 0) = points t false first (top 0) ∧
    points t k first (top 1) = points t false first (top 1) := by
  have u : ∀ t k : Bool, (all fun i => all fun j =>
      decide ((if t then parity F i * points t k j i * parity F j else points t k j i)
        = points t k i j))=true ∧ (∀ j : Fin 2, points t k first (top j) ≠ 0) ∧
      points t k first (bot 0) ≠ 0 ∧ points t k first (top 0) = points t false first (top 0) ∧
      points t k first (top 1) = points t false first (top 1) := by decide +kernel
  refine ⟨Matrix.ext fun i j => ?_,(u t k).2⟩
  have eq := of_decide_eq_true (each (each (u t k).1 i) j)
  cases t <;> simpa [reflect,mirror,Matrix.diagonal_mul,Matrix.mul_diagonal] using eq

theorem flip (t k : Bool) : points t k=if k then mirror (points t false) else points t false := by
  cases k
  · rfl
  have u : ∀ t : Bool, (all fun i => all fun j =>
      decide (points t true i j=parity F i * points t false i j * parity F j))=true :=
    by decide +kernel
  ext i j
  simpa [mirror,Matrix.diagonal_mul,Matrix.mul_diagonal] using
    of_decide_eq_true (each (each (u t) i) j)

theorem seed_injective (t : Bool) : Function.Injective (fun k => points t k first (bot 0)) := by
  intro x y
  exact (show ∀ t x y : Bool, points t x first (bot 0) = points t y first (bot 0) → x=y
    by decide +kernel) t x y
end SP03.Triple.Dense
