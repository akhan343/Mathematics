module
public import SP03.PackSeries
public import SP03.PackGrid

/-! Every pair of corresponding edges in the symbolic and bounded path networks carries matching jets. -/
@[expose] public section
namespace SP03.Merge.Pack
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

set_option exponentiation.threshold 17000
open Polynomial
noncomputable section

open List
section Rel
variable {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
  {l : List α} {l' : List β}
theorem rel_append {k : List α} {k' : List β}
    (h : Forall₂ R l l') (g : Forall₂ R k k') : Forall₂ R (l++k) (l'++k') := by
  induction h with
  | nil => exact g
  | cons t _ ih => exact .cons t ih

theorem rel_same (l : List α) {f : α → γ} {g : α → δ}
    (h : ∀ x, S (f x) (g x)) : Forall₂ S (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons x _ ih => exact .cons (h x) ih

theorem rel_maps (h : Forall₂ R l l') {f : α → γ} {g : β → δ}
    (e : ∀ x y, R x y → S (f x) (g y)) : Forall₂ S (l.map f) (l'.map g) := by
  induction h with
  | nil => exact .nil
  | cons t _ ih => exact .cons (e _ _ t) ih

theorem rel_fold (h : Forall₂ R l l') {f : γ → α → γ} {g : δ → β → δ}
    {a : γ} {b : δ} (e : S a b)
    (u : ∀ i j x y, S i j → R x y → S (f i x) (g j y)) :
    S (l.foldl f a) (l'.foldl g b) := by
  induction h generalizing a b with
  | nil => exact e
  | cons t _ ih => exact ih (u _ _ _ _ e t)

theorem same_fold (l : List α) {f : γ → α → γ} {g : δ → α → δ}
    {a : γ} {b : δ} (e : S a b)
    (u : ∀ i j x, S i j → S (f i x) (g j x)) :
    S (l.foldl f a) (l.foldl g b) := by
  induction l generalizing a b with
  | nil => exact e
  | cons x _ ih => exact ih (u _ _ x e)

theorem rel_get (h : Forall₂ R l l') (i : ℕ) {x : α} {y : β} (a : R x y) :
    R (l[i]?.getD x) (l'[i]?.getD y) := by
  induction h generalizing i with
  | nil => simpa
  | cons e _ ih => cases i with
    | zero => exact e
    | succ i => exact ih i
end Rel

theorem regular_ok (s : List ℤ) : Rep (Form.regular s) (regular s) := by
  unfold Form.regular regular
  exact same_fold s (rep_num 1) fun _ _ x a => (a.mul (time.add (inverse_const x))).trim

theorem stop_ok (p : Plane) (s : State) : Rep (Form.endAt p s) (endAt p s) := by
  unfold Form.endAt endAt
  split
  · exact ((time_power _).mul (regular_ok _)).trim
  · exact time_power _

theorem interaction_ok (Y S : List ℤ) (x : ℤ) :
    Rep (Form.interaction Y S x) (interaction Y S x) := by
  unfold Form.interaction interaction
  refine same_fold Y (rep_num 1) ?_
  intro i j y a
  split
  · exact (a.mul (positional _)).trim
  · exact (a.mul (negative _)).trim

theorem chern_ok (Y S : List ℤ) : Rep (Form.chern Y S) (chern Y S) := by
  unfold Form.chern chern
  refine same_fold Y (rep_num 1) ?_
  intro i j y a
  refine (a.mul (same_fold S (rep_num 1) ?_)).trim
  exact fun _ _ x b => (b.mul (inverse_series _)).trim

inductive StepRel (α : Type) : α × Form.Arc → α × Arc → Prop
  | same (a : α) (ids : List ℤ) (h : ℤ) {x y} (b : Rep x y) :
    StepRel α (a,⟨ids,h,x⟩) (a,⟨ids,h,y⟩)

inductive EdgeRel : Form.Edge → Edge → Prop
  | same (p : ℕ) (b : Bool) (ids : List ℤ) (h : ℤ) {x y} (e : Rep x y) :
    EdgeRel ⟨p,b,⟨ids,h,x⟩⟩ ⟨p,b,⟨ids,h,y⟩⟩

inductive NodeRel : Form.Node → Node → Prop
  | same (ids : List ℤ) (i : ℕ) {x y a b c d}
      (e : Rep x y) (s : Forall₂ EdgeRel a b) (t : Forall₂ EdgeRel c d) :
    NodeRel ⟨ids,i,x,a,c⟩ ⟨ids,i,y,b,d⟩

theorem exits_ok (p : Plane) (s : State) :
    Forall₂ (StepRel State) (Form.routes p s) (routes p s) := by
  unfold Form.routes routes
  refine rel_append ?_ (rel_same _ ?_)
  · split
    · exact .cons (.same _ _ _ (rep_num 1)) .nil
    · exact .nil
  · rintro ⟨x,y⟩
    exact .same _ _ _ (regular_ok _)

theorem inward_ok (p : Plane) (i j : ℕ) {l l'} (a : Forall₂ (StepRel State) l l') :
    Forall₂ EdgeRel
      ((l.map fun e => ((states p).idxOf e.1,e.2)).filterMap fun (k,e) =>
        if k == i then some (Form.Edge.mk (i-j-1) (j==0) e) else none)
      ((l'.map fun e => ((states p).idxOf e.1,e.2)).filterMap fun (k,e) =>
        if k == i then some (Edge.mk (i-j-1) (j==0) e) else none) := by
  induction a with
  | nil => exact .nil
  | cons r _ ih =>
    cases r with
    | same t _ _ h =>
      by_cases z : ((states p).idxOf t == i) = true <;>
        simp only [map_cons,filterMap_cons,z,ite_true]
      · exact .cons (.same _ _ _ _ h) ih
      · exact ih

theorem network_ok (p : Plane) : Forall₂ NodeRel (Form.network p) (network p) := by
  unfold Form.network network
  apply rel_same
  rintro ⟨s,i⟩
  refine .same _ _ (stop_ok p s) ?_ ?_
  · generalize (states p).zipIdx = L
    induction L with
    | nil => exact .nil
    | cons z _ ih =>
      simp only [map_cons,flatMap_cons]
      exact rel_append (inward_ok p i z.2 (exits_ok p z.1)) ih
  · apply rel_maps (exits_ok p s)
    intro x y h
    cases h with
    | same _ _ _ e => exact .same _ _ _ _ e

end
end SP03.Merge.Pack
