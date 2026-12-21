module
public import SP03.FlowTreeCapacity
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! Determining the permitted heads of a merge of two ordered chains. -/
@[expose] public section
noncomputable section
namespace SP03.CaseFlow
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {α ι K : Type*} [Field K]

namespace Traversal

variable [DecidableEq α] {a b x : α} {L R V W : List α}

theorem is_insertion (x : α) : insertions x = List.permutations'Aux x := by
  funext l
  induction l with
  | nil => rfl
  | cons b l ih => rw [insertions,List.permutations'Aux,ih]

theorem is_orders (l : List α) : orders l = l.permutations' := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [orders,List.permutations',ih,is_insertion]

theorem orders_nodup (h : L.Nodup) : (orders L).Nodup := by
  rw [is_orders,← (List.permutations_perm_permutations' L).nodup_iff]
  exact List.nodup_permutations _ h

def permute (L : List α) := (orders L).toFinset

theorem permute_iff : W ∈ permute L ↔ W.Perm L := by
  rw [permute,is_orders,List.mem_toFinset,List.mem_permutations']

def follow (f : α → α → K) (L : List α) := L.IsChain (fun i j => f j i=0)

variable {f : α → α → K} {z : α → K}

theorem earlier (p : follow f (a::L)) (d : (a::L).Nodup) (h : x ∈ L) :
    ∃ y ∈ a::L, x ≠ y ∧ f x y=0 := by
  induction L generalizing a with
  | nil => simp at h
  | cons b L ih =>
    obtain ⟨u,v⟩ := List.isChain_cons_cons.mp p
    obtain ⟨n,t⟩ := List.nodup_cons.mp d
    rcases List.mem_cons.mp h with rfl|e
    · exact ⟨a,by simp,by rintro rfl; simp at n,u⟩
    obtain ⟨y,m,k⟩ := ih v t e
    exact ⟨y,List.mem_cons_of_mem _ m,k⟩

theorem suppressed (p : follow f (a::L)) (d : (a::L).Nodup) (h : x ∈ L)
    (t : ∀ y ∈ a::L, y ∈ x::W) : row f x W=0 := by
  obtain ⟨y,k,n,o⟩ := earlier p d h
  exact List.prod_eq_zero (List.mem_map.mpr
    ⟨y,(List.mem_cons.mp (t y k)).resolve_left n.symm,o⟩)

def jump (z : α → K) (last : Option α) (x : α) :=
  match last with
  | none => 1
  | some y => (z x-z y)⁻¹

def lead (z : α → K) (last : Option α) (W : List α) :=
  match W with
  | [] => 1
  | x::_ => jump z last x

def running (z : α → K) (f : α → α → K) (last : Option α) (W : List α) :=
  lead z last W * score z f W

def walk (z : α → K) (f : α → α → K) (last : Option α) (L : List α) :=
  ∑ W ∈ permute L, running z f last W

def pick (z : α → K) (f : α → α → K) (last : Option α) (L : List α) (x : α) :=
  ∑ W ∈ permute L, if W.head? = some x then running z f last W else 0

theorem run_step (z : α → K) (f : α → α → K) (last : Option α) (V : List α) (a : α) :
    running z f last (a::V) = jump z last a * row f a V * running z f (some a) V := by
  have h : lead z (some a) V = gap z a V := by cases V <;> rfl
  rw [running,running,h,score,lead]
  ring

theorem pick_eq (z : α → K) (f : α → α → K) (last : Option α) (p : L.Perm (a::V)) :
    pick z f last L a = jump z last a * row f a V * walk z f (some a) V := by
  rw [pick,walk,mul_sum,← sum_filter]
  symm
  refine sum_bij (fun w _ => a::w) ?_ (fun _ _ _ _ e => List.cons_injective e) ?_ ?_
  · intro w h
    exact mem_filter.mpr ⟨permute_iff.mpr (((permute_iff.mp h).cons a).trans p.symm),rfl⟩
  · intro w h
    obtain ⟨t,k⟩ := mem_filter.mp h
    cases w with
    | nil => simp at k
    | cons b w =>
      simp only [List.head?_cons,Option.some.injEq] at k
      subst b
      exact ⟨w,permute_iff.mpr ((permute_iff.mp t).trans p).cons_inv,rfl⟩
  intro w h
  rw [run_step,row_perm f a (permute_iff.mp h)]

theorem init (z : α → K) (w : Walls α K) (h : L.Nodup) :
    walk z w.wt none L = words z L w := by
  have r (W : List α) : running z w.wt none W = score z w.wt W := by cases W <;> simp [running,lead,jump]
  simp only [walk,permute,words,r]
  exact List.sum_toFinset _ (orders_nodup h)

theorem single (z : α → K) (last : Option α) (p : follow f (a::L)) (n : (a::L).Nodup) :
    walk z f last (a::L) = jump z last a * row f a L * walk z f (some a) L := by
  rw [← pick_eq z f last (List.Perm.refl (a::L)),walk,pick]
  refine sum_congr rfl ?_
  intro W m
  have t := permute_iff.mp m
  cases W with
  | nil => simp at t
  | cons x W =>
    by_cases d : x=a
    · simp [d]
    have k := (List.mem_cons.mp (t.mem_iff.mp List.mem_cons_self)).resolve_left d
    have b := suppressed p n k (fun _ h => t.mem_iff.mpr h)
    simp [run_step,b,d]

theorem both (z : α → K) (last : Option α) (p : follow f (a::L)) (q : follow f (b::R))
    (n : (a::L ++ b::R).Nodup) :
    walk z f last (a::L ++ b::R) =
      jump z last a * row f a (L ++ b::R) * walk z f (some a) (L ++ b::R) +
      jump z last b * row f b (a::L ++ R) * walk z f (some b) (a::L ++ R) := by
  rw [← pick_eq z f last (List.Perm.refl (a::(L ++ b::R))),
      ← pick_eq z f last (List.perm_middle (l₁:=a::L) (l₂:=R) (a:=b)),walk,pick,pick]
  change _ = (∑ W ∈ permute (a::L ++ b::R), _) + _
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro W m
  have t := permute_iff.mp m
  have ab := (List.nodup_append.mp n).2.2 a List.mem_cons_self b List.mem_cons_self
  cases W with
  | nil => simp at t
  | cons x W =>
    by_cases d : x=a
    · simp [d,ab]
    by_cases k : x=b
    · simp [k,ab.symm]
    have g : row f x W=0 := by
      rcases List.mem_append.mp (t.mem_iff.mp List.mem_cons_self) with u|u
      · exact suppressed p n.of_append_left ((List.mem_cons.mp u).resolve_left d)
          (fun _ h => t.mem_iff.mpr (List.mem_append_left _ h))
      exact suppressed q n.of_append_right ((List.mem_cons.mp u).resolve_left k)
        (fun _ h => t.mem_iff.mpr (List.mem_append_right _ h))
    simp [run_step,g,d,k]
end Traversal

end SP03.CaseFlow
end
