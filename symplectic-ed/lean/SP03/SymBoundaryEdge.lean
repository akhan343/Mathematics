module
public import SP03.SymBoundaryShift
public import SP03.SymBoundaryStart

/-! Only canonical, unretained monomials need row reductions in the
middle degrees. Put the eliminated trace variable last in the order.
Products involving it are therefore handled by the first table. -/
@[expose] public section
noncomputable section
namespace SP03.SymBoundary
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace Tail

def order (i : Letter) : ℕ := if i = 0 then 32 else i.val
variable {p : Bool} {l m n d : ℕ}

def Edge (p : Bool) (d : ℕ) (w : ListOf l F) (a : Fin m → Slot l)
    (b : Fin n → Slot m) : Prop :=
  ∀ i j, order i ≤ order (a j).1 → (i,j) ∉ Set.range b →
    X i * selected w a j ∈ space p (d+1) (selected (selected w a) b)

def AllSteps (p : Bool) (d : ℕ) (w : ListOf l F) (u : ListOf m F) : Prop :=
  ∀ i, sends i (space p d w) (space p (d+1) u)

variable {w : ListOf l F} {a : Fin m → Slot l} {b : Fin n → Slot m}

theorem grow (prior : AllSteps p d w (selected w a)) (h : Edge p (d+1) w a b) :
    AllSteps p (d+1) (selected w a) (selected (selected w a) b) := by
  intro i
  induction i using WellFounded.induction (measure order).wf with
  | h i ih =>
    apply extend i le_sup_right
    intro j
    rcases le_or_gt (order i) (order (a j).1) with he | he
    · by_cases e : (i,j) ∈ Set.range b
      · obtain ⟨k,hk⟩ := e
        apply Submodule.mem_sup_left
        apply Submodule.subset_span
        refine ⟨k,?_⟩
        change X (b k).1 * selected w a (b k).2 = _
        rw [hk]
      exact h i j he e
    · change X i * (X (a j).1 * w (a j).2) ∈ _
      rw [mul_left_comm]
      exact ih (a j).1 he _ (prior i _ (Submodule.mem_sup_left
        (Submodule.subset_span ⟨(a j).2,rfl⟩)))

abbrev letters : ListOf 32 F := fun i => X i

def links : Fin 400 → Slot 32 := fun j => pair Tables.cols (Fin.natAdd 128 j)

theorem second (p : Bool) : AllSteps p 1 letters (selected letters links) :=
  fun i _ h => Steps.step (first p) h i

theorem advance {u : ListOf m F} (s : AllSteps p d w u)
    (h : ∀ i : Letter, (X i : R)^d ∈ space p d w) :
    ∀ i : Letter, (X i : R)^(d+1) ∈ space p (d+1) u := by
  intro i
  rw [pow_succ']
  exact s i _ (h i)

/-- A compact sequence of 20-bit suffix links, 64 per integer. -/
def link (data : Array ℕ) {n : ℕ} (m : ℕ) (hm : 0 < m) (j : Fin n) : Slot m :=
  let z := (row data (j.val / 64) >>> (20*(j.val % 64))) % 1048576
  (⟨z%32,Nat.mod_lt _ (by decide : 0<32)⟩,⟨(z/32)%m,Nat.mod_lt _ hm⟩)

def takeIndex (data : Array ℕ) {n : ℕ} (m : ℕ) (hm : 0 < m) (j : Fin n) : Fin m :=
  ⟨row data j.val % m,Nat.mod_lt _ hm⟩

#print axioms grow
end Tail
end SP03.SymBoundary
end
