module
public import SP03.FlowTreeQueue
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! Traversing left labels forward and right labels in reverse. Every inter-chain factor is evaluated at a left step. -/
@[expose] public section
noncomputable section
namespace SP03.CaseFlow
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {α ι K : Type*} [Field K]

namespace Traversal

variable [DecidableEq α] {a b x : α} {L R V W : List α}


/-- Charges postponed from a right step until a particular left vertex is visited. -/
def charge (f : α → α → K) (seen : List α) (a : α) := (seen.map (fun y => f y a)).prod

/-- Product of all postponed charges. -/
def bill (f : α → α → K) (seen L : List α) := (seen.map (fun y => row f y L)).prod

variable {f : α → α → K} {z : α → K}

theorem row_append (f : α → α → K) (a : α) (L R : List α) :
    row f a (L++R) = row f a L * row f a R := by simp [row]

@[simp] theorem bill_nil (f : α → α → K) (seen : List α) :
    bill f seen [] = 1 := by
  induction seen with
  | nil => rfl
  | cons b seen ih => simp [bill,row] at ih ⊢

theorem bill_right (f : α → α → K) (b : α) (seen L : List α) :
    bill f (b::seen) L = row f b L * bill f seen L := by simp [bill]

theorem bill_left (f : α → α → K) (a : α) (seen L : List α) :
    bill f seen (a::L) = charge f seen a * bill f seen L := by
  induction seen with
  | nil => simp [bill,charge]
  | cons b seen ih =>
    rw [bill_right,ih,bill_right]
    have h : charge f (b::seen) a = f b a * charge f seen a := by simp [charge]
    have q : row f b (a::L) = f b a * row f b L := by simp [row]
    rw [q,h]
    ring

def left (z : α → K) (f : α → α → K) (last : Option α) (seen : List α)
    (a : α) (L R : List α) :=
  jump z last a * row f a L * row f a R * charge f seen a

def right (z : α → K) (f : α → α → K) (last : Option α) (b : α) (R : List α) :=
  jump z last b * row f b R

/-- Two-queue interleaving. Supply the second queue in the desired traversal order.
Right steps do not require consulting the left queue. -/
def run (z : α → K) (f : α → α → K) : Option α → List α → List α → List α → K
  | _, _, [], [] => 1
  | last, seen, a::L, [] =>
      left z f last seen a L [] * run z f (some a) seen L []
  | last, seen, [], b::R =>
      right z f last b R * run z f (some b) (b::seen) [] R
  | last, seen, a::L, b::R =>
      left z f last seen a L (b::R) * run z f (some a) seen L (b::R) +
      right z f last b R * run z f (some b) (b::seen) (a::L) R
termination_by _ _ L R => L.length + R.length
decreasing_by all_goals simp_wf

theorem invariant (z : α → K) (last : Option α) (seen : List α)
    (p : follow f L) (q : follow f R) (n : (L ++ R).Nodup) :
    run z f last seen L R = bill f seen L * walk z f last (L++R) := by
  induction L generalizing last seen R with
  | nil =>
    induction R generalizing last seen with
    | nil => simp [run,walk,permute,orders,running,lead,score]
    | cons b R ih =>
      simp only [List.nil_append] at n ⊢
      rw [run,ih _ _ q.tail (List.nodup_cons.mp n).2,single z last q n]
      simp [right]
  | cons a L ihL =>
    induction R generalizing last seen with
    | nil =>
      have t := List.nodup_cons.mp n.of_append_left
      rw [run,ihL _ _ p.tail q (by simpa using t.2),bill_left]
      simp only [List.append_nil]
      rw [single z last p n.of_append_left,left]
      have e : row f a [] = 1 := rfl
      rw [e]
      ring
    | cons b R ihR =>
      have m := (List.nodup_cons.mp ((List.perm_middle (l₁:=a::L) (l₂:=R) (a:=b)).nodup_iff.mp n)).2
      rw [run,ihL _ _ p.tail q (List.nodup_cons.mp n).2,ihR _ _ q.tail m,
        both z last p q n,bill_right,bill_left,row_append,row_append,left,right]
      ring

theorem run_words (z : α → K) (w : Walls α K) (p : follow w.wt L)
    (q : follow w.wt R) (n : (L ++ R).Nodup) :
    run z w.wt none [] L R = words z (L++R) w := by
  rw [invariant _ _ _ p q n,init _ _ n]
  simp [bill]

theorem run_contract (z : α → K) (w : Walls α K) (p : follow w.wt L)
    (q : follow w.wt R) (n : (L ++ R).Nodup) (u : Function.Injective z) :
    run z w.wt none [] L R = contract z (L++R) w := by
  rw [run_words _ _ p q n,contract_eq z _ _ n u]

end Traversal

end SP03.CaseFlow
end
