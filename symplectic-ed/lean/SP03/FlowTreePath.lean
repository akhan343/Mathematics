module
public import SP03.FlowTreeState

/-! An uncompressed fixed pair of records using the polynomial operations of Merge.Form. -/
@[expose] public section
noncomputable section
namespace SP03.CaseFlow
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {α ι K : Type*} [Field K]

namespace Packed
open Polynomial Merge
variable (φ : ℤ[X] →+* K) (u : Function.Injective φ)

open Traversal

structure Record (α : Type*) where
  labels : α → List ℤ
  lev : α → Level
  pay : α → Form
  Y : List ℤ
  radical : List ℤ

namespace Record
variable (Q : Record α) {L R seen : List α} {a b : α} {last : Option α}
    {f : α → α → K}

def z (x : α) := level φ (Q.lev x)

def hop (last : Option α) (x : α) : Form :=
  match last with
  | none => 1
  | some y => Form.gap (Q.lev y) (Q.lev x)

def payLeft (last : Option α) (seen : List α) (a : α) : Form :=
  Form.multiply (Q.hop last a * Q.pay a) Q.Y (active Q.labels Q.radical seen) (Q.labels a)

def payRight (last : Option α) (b : α) : Form := Q.hop last b * Q.pay b

/-- Fixed records, using the actual cross weights, previous-level gaps and edge costs.
For the right argument use the reverse order of the right record. -/
def path : Option α → List α → List α → List α → Form
  | _, _, [], [] => 1
  | last, seen, a::L, [] => Q.payLeft last seen a * path (some a) seen L []
  | last, seen, [], b::R => Q.payRight last b * path (some b) (b::seen) [] R
  | last, seen, a::L, b::R =>
      Q.payLeft last seen a * path (some a) seen L (b::R) +
      Q.payRight last b * path (some b) (b::seen) (a::L) R
termination_by _ _ L R => L.length + R.length
decreasing_by all_goals simp_wf

def total (last : Option α) (seen L R : List α) :=
  evalForm φ (Q.path last seen L R * Form.chern (L.flatMap Q.labels) Q.Y)

def coeffL (last : Option α) (seen : List α) (a : α) :=
  evalForm φ (Q.payLeft last seen a * Form.chern (Q.labels a) Q.Y)

def coeffR (last : Option α) (b : α) := evalForm φ (Q.payRight last b)

theorem chern_add (P A Y : List ℤ) :
    evalForm φ (Form.chern (P++A) Y) =
      evalForm φ (Form.chern P Y) * evalForm φ (Form.chern A Y) := by
  rw [chern,chern,chern]
  simp [rectangle]

theorem total_nil (last : Option α) (seen : List α) : Q.total φ last seen [] [] = 1 := by
  simp [total,path,chern,rectangle]

theorem total_left (last : Option α) (seen : List α) (a : α) (L : List α) :
    Q.total φ last seen (a::L) [] = Q.coeffL φ last seen a * Q.total φ (some a) seen L [] := by
  simp only [total,path,List.flatMap_cons,mul,chern_add,coeffL]
  ring

theorem total_right (last : Option α) (seen : List α) (b : α) (R : List α) :
    Q.total φ last seen [] (b::R) = Q.coeffR φ last b * Q.total φ (some b) (b::seen) [] R := by
  simp only [total,path,mul,coeffR]
  ring

include u in
theorem total_both (last : Option α) (seen : List α) (a b : α) (L R : List α) :
    Q.total φ last seen (a::L) (b::R) =
      Q.coeffL φ last seen a * Q.total φ (some a) seen L (b::R) +
      Q.coeffR φ last b * Q.total φ (some b) (b::seen) (a::L) R := by
  simp only [total,path,List.flatMap_cons,mul,add φ u,chern_add,coeffL,coeffR]
  ring

structure Legal : Prop where
  height : ∀ i, (Q.lev i).h.natAbs ≤ 128
  apart : ∀ i j, i ≠ j → (Q.lev i).right=(Q.lev j).right → (Q.lev i).h ≠ (Q.lev j).h
  small : ∀ a, ∀ x ∈ Q.labels a, ∀ y ∈ Q.Y, (x+y).natAbs ≤ 256
  unique : Q.Y.Nodup

def tax (last : Option α) : K := if last.isSome then φ X else 1

include u in
theorem hop_eq (e : Q.Legal) (d : last ≠ some a) :
    evalForm φ (Q.hop last a) = tax φ last * jump (Q.z φ) last a := by
  cases last with
  | none => simp [hop,tax,Traversal.jump]
  | some y =>
    have n : y ≠ a := fun t => d (congrArg _ t)
    exact gap φ u _ _ (e.height _) (e.height _) (e.apart y a n)

def leftCost (a : α) := evalForm φ (Q.pay a) * rectangle (behind φ) (Q.labels a) Q.radical
def rightCost (b : α) := evalForm φ (Q.pay b)

theorem row_one (h : (a::L).Pairwise (fun x y => f x y=1)) : row f a L=1 := by
  have q := (List.pairwise_cons.mp h).1
  unfold row
  apply List.prod_eq_one
  intro x m
  obtain ⟨y,t,rfl⟩ := List.mem_map.mp m
  exact q y t

end Record

end Packed

end SP03.CaseFlow
end
