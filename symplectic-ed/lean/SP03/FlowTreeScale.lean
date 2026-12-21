module
public import SP03.FlowTreeReady

/-! Factoring out the scale, ordinary weights and radical entries from a polynomial path sum. -/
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

def scale (last : Option α) (n : ℕ) :=
  (φ X)^(n - if last.isSome then 0 else 1)

theorem scale_step (last : Option α) (a : α) (n : ℕ) :
    scale φ last (n+1) = tax φ last * scale φ (some a) n := by
  cases last <;> simp [scale,tax,pow_succ']

/-- The scale includes one power of the parameter per consecutive gap. -/
def cost (last : Option α) (L R : List α) :=
  scale φ last (L.length+R.length) * (L.map (Q.leftCost φ)).prod * (R.map (Q.rightCost φ)).prod

theorem cost_left (last : Option α) (a : α) (L R : List α) :
    Q.cost φ last (a::L) R =
      tax φ last * Q.leftCost φ a * Q.cost φ (some a) L R := by
  simp only [cost,List.length_cons,Nat.succ_add,scale_step φ last a,List.map_cons,List.prod_cons]
  ring

theorem cost_right (last : Option α) (b : α) (L R : List α) :
    Q.cost φ last L (b::R) =
      tax φ last * Q.rightCost φ b * Q.cost φ (some b) L R := by
  simp only [cost,List.length_cons,Nat.add_succ,scale_step φ last b,List.map_cons,List.prod_cons]
  ring

variable {φ Q}
include u in
theorem Ready.total_eq (e : Q.Legal) (s : Q.Ready φ f last seen L R) :
    Q.total φ last seen L R = Q.cost φ last L R * run (Q.z φ) f last seen L R := by
  induction L generalizing last seen R with
  | nil =>
    induction R generalizing last seen with
    | nil =>
      rw [total_nil,run]
      simp [cost,scale]
    | cons b R ih =>
      rw [total_right,s.right_eq u e,ih s.take_right,run,cost_right]
      ring
  | cons a L ihL =>
    induction R generalizing last seen with
    | nil =>
      rw [total_left,s.left_eq u e,ihL s.take_left,run,cost_left]
      ring
    | cons b R ihR =>
      rw [total_both φ u,s.left_eq u e,s.right_eq u e,
        ihL s.take_left,ihR s.take_right,run,mul_add]
      conv_rhs =>
        lhs
        rw [cost_left]
      conv_rhs =>
        rhs
        rw [cost_right]
      ring

variable [DecidableEq α]

include u in
theorem record_contract (e : Q.Legal) (w : Walls α K)
    (s : Q.Ready φ w.wt none [] L R)
    (p : follow w.wt L) (q : follow w.wt R) (d : Function.Injective (Q.z φ)) :
    Q.total φ none [] L R = Q.cost φ none L R * contract (Q.z φ) (L++R) w := by
  rw [s.total_eq u e,run_contract _ _ p q s.distinct d]

include u in
theorem record_words (e : Q.Legal) (w : Walls α K)
    (s : Q.Ready φ w.wt none [] L R)
    (p : follow w.wt L) (q : follow w.wt R) :
    Q.total φ none [] L R = Q.cost φ none L R * words (Q.z φ) (L++R) w := by
  rw [s.total_eq u e,run_words _ _ p q s.distinct]

end Record

end Packed

end SP03.CaseFlow
end
