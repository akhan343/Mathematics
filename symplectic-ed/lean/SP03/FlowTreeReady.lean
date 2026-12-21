module
public import SP03.FlowTreePath

/-! Matching a pair of records and their remaining order queues with a wall system. -/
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

namespace Record
variable (Q : Record α) {L R seen : List α} {a b : α} {last : Option α}
    {f : α → α → K}

structure Ready (f : α → α → K) (last : Option α) (seen L R : List α) : Prop where
  distinct : (L++R).Nodup
  gap : ∀ x ∈ L++R, last ≠ some x
  sameL : L.Pairwise (fun x y => f x y=1)
  sameR : R.Pairwise (fun x y => f x y=1)
  forward : ∀ x ∈ L, ∀ y ∈ R, cells φ Q.labels f x y
  restored : ∀ x ∈ L, ∀ y ∈ seen, cells φ Q.labels f x y
  partition : state Q.labels Q.radical Q.Y R seen

variable {φ Q}

theorem Ready.take_left (s : Q.Ready φ f last seen (a::L) R) :
    Q.Ready φ f (some a) seen L R := by
  obtain ⟨h,n⟩ := List.nodup_cons.mp s.distinct
  exact ⟨n,fun _ t k => h (Option.some.inj k ▸ t),s.sameL.tail,s.sameR,
    fun _ t => s.forward _ (List.mem_cons_of_mem _ t),
    fun _ t => s.restored _ (List.mem_cons_of_mem _ t),s.partition⟩

theorem Ready.take_right (s : Q.Ready φ f last seen L (b::R)) :
    Q.Ready φ f (some b) (b::seen) L R := by
  have m := (List.perm_middle (l₁:=L) (l₂:=R) (a:=b)).nodup_iff.mp s.distinct
  obtain ⟨h,n⟩ := List.nodup_cons.mp m
  refine ⟨n,fun _ t k => h (Option.some.inj k ▸ t),s.sameL,s.sameR.tail,
    fun _ t _ v => s.forward _ t _ (List.mem_cons_of_mem _ v),?_,move _ _ s.partition⟩
  intro x t y w
  rcases List.mem_cons.mp w with rfl|e
  · exact s.forward _ t _ List.mem_cons_self
  exact s.restored _ t _ e

include u in
theorem Ready.left_eq (e : Q.Legal) (s : Q.Ready φ f last seen (a::L) R) :
    Q.coeffL φ last seen a = tax φ last * Q.leftCost φ a *
      Traversal.left (Q.z φ) f last seen a L R := by
  have d := s.gap a (List.mem_append_left _ List.mem_cons_self)
  rw [coeffL,payLeft,on_left φ u _ _ e.unique s.partition
    (s.forward _ List.mem_cons_self) (s.restored _ List.mem_cons_self)
    (e.small a),mul,hop_eq φ u Q e d,leftCost,Traversal.left,row_one s.sameL]
  ring

include u in
theorem Ready.right_eq (e : Q.Legal) (s : Q.Ready φ f last seen L (b::R)) :
    Q.coeffR φ last b = tax φ last * Q.rightCost φ b *
      Traversal.right (Q.z φ) f last b R := by
  have d := s.gap b (List.mem_append_right _ List.mem_cons_self)
  rw [coeffR,payRight,mul,hop_eq φ u Q e d,rightCost,Traversal.right,row_one s.sameR]
  ring

end Record

end Packed

end SP03.CaseFlow
end
