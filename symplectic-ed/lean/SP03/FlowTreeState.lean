module
public import SP03.FlowTreeTensor

/-! The waiting, restored and radical labels in the reverse traversal. -/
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

variable (P : α → List ℤ) (T : List ℤ)
    {Y : List ℤ} {f : α → α → K} {R seen : List α} {a b : α}

/-- A right label is in the current chart exactly when it is restored or radical. -/
def active (seen : List α) := seen.flatMap P ++ T
def state (Y : List ℤ) (R seen : List α) := Y.Perm (R.flatMap P ++ active P T seen)

theorem move (h : state P T Y (b::R) seen) : state P T Y R (b::seen) := by
  simp only [state,active,List.flatMap_cons,List.append_assoc] at h ⊢
  exact h.trans (List.perm_append_comm_assoc _ _ _)

/-- Chamber weights for the entries of a tensor cell after its denominator is included. -/
def ahead (_ _ : ℤ) : K := -1
def behind (x y : ℤ) : K := weight φ (x+y)/(1+weight φ (x+y))

def cells (f : α → α → K) (a b : α) :=
  f a b = rectangle ahead (P a) (P b) ∧ f b a = rectangle (behind φ) (P a) (P b)

theorem forward (h : ∀ j ∈ R, cells φ P f a j) :
    rectangle ahead (P a) (R.flatMap P) = row f a R := by
  induction R with
  | nil =>
    induction P a with
    | nil => simp [rectangle,row]
    | cons x L ih => simpa [rectangle_cons] using ih
  | cons b R ih =>
    rw [List.flatMap_cons,rectangle_append,← (h b List.mem_cons_self).1,
      ih (fun _ d => h _ (List.mem_cons_of_mem _ d))]
    simp [row]

theorem backward (h : ∀ j ∈ seen, cells φ P f a j) :
    rectangle (behind φ) (P a) (seen.flatMap P) = charge f seen a := by
  induction seen with
  | nil =>
    induction P a with
    | nil => simp [rectangle,charge]
    | cons x L ih => simpa [rectangle_cons] using ih
  | cons b R ih =>
    rw [List.flatMap_cons,rectangle_append,← (h b List.mem_cons_self).2,
      ih (fun _ d => h _ (List.mem_cons_of_mem _ d))]
    simp [charge]

theorem partition (n : Y.Nodup) (s : state P T Y R seen)
    (w : ∀ j ∈ R, cells φ P f a j) (r : ∀ j ∈ seen, cells φ P f a j) :
    rectangle (factor φ (active P T seen)) (P a) Y =
      row f a R * charge f seen a * rectangle (behind φ) (P a) T := by
  have d := (List.nodup_append.mp (s.nodup_iff.mp n)).2.2
  have q : rectangle (factor φ (active P T seen)) (P a) (R.flatMap P) =
      rectangle (ahead (K:=K)) (P a) (R.flatMap P) := by
    refine rectangle_congr ?_
    intro x _ y t
    have k : y ∉ active P T seen := fun e => d _ t _ e rfl
    simp [factor,ahead,k]
  have e : rectangle (factor φ (active P T seen)) (P a) (active P T seen) =
      rectangle (behind φ) (P a) (active P T seen) := by
    refine rectangle_congr ?_
    intro x _ y t
    simp [factor,behind,t]
  rw [rectangle_perm _ _ s,rectangle_append,q,e,forward φ P w,active,
      rectangle_append,backward φ P r,mul_assoc]

include u in
theorem on_left (n : Y.Nodup) (s : state P T Y R seen)
    (w : ∀ j ∈ R, cells φ P f a j) (r : ∀ j ∈ seen, cells φ P f a j)
    (h : ∀ x ∈ P a, ∀ y ∈ Y, (x+y).natAbs ≤ 256) (e : Form) :
    evalForm φ (Form.multiply e Y (active P T seen) (P a) * Form.chern (P a) Y) =
      evalForm φ e * (row f a R * charge f seen a * rectangle (behind φ) (P a) T) := by
  rw [normalized φ u _ _ _ _ h,partition φ P T n s w r]

include u in
theorem on_stop (Y B : List ℤ) (e : Form)
    (h : ∀ x ∈ B, ∀ y ∈ Y, (x+y).natAbs ≤ 256) :
    evalForm φ (Form.multiply e Y Y B * Form.chern B Y) =
      evalForm φ e * rectangle (behind φ) B Y := by
  rw [normalized φ u _ _ _ _ h]
  congr 1
  refine rectangle_congr ?_
  intro _ _ _ t
  simp [factor,behind,t]

end Packed

end SP03.CaseFlow
end
