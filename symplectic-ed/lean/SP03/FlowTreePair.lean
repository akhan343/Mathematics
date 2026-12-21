module
public import SP03.FlowTreeOrbit

/-! For each fixed record pair the polynomial merge path sum equals a scaled affine vertex sum. -/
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

variable [CharZero K] [DecidableEq α] [DecidableEq ι]
    {Q : Record α} {f : Arrangement α ι K} {L R : List α} {S : Finset ι}
    {rank : α → ℕ} {m b : ι → K}

def levelPoly (i : Level) : ℤ[X] := if i.right then -1-X*C i.h else X*C i.h

theorem level_image (i : Level) : φ (levelPoly i)=level φ i := by
  simp only [levelPoly,level,weight]
  split <;> simp

variable {φ}

include u in
theorem Record.Legal.injective (e : Q.Legal) : Function.Injective (Q.z φ) := by
  intro x y h
  by_contra ne
  unfold Record.z at h
  rw [← level_image,← level_image] at h
  have p := u h
  have v := congrArg (Polynomial.eval (0 : ℤ)) p
  have w := congrArg (Polynomial.eval (1 : ℤ)) p
  have m := e.apart x y ne
  cases i : (Q.lev x).right <;> cases j : (Q.lev y).right <;>
    simp [levelPoly,i,j] at v w m <;> omega

theorem Cover.ready (C : Cover φ Q f S L R m b) (h : f.Chains S rank L R)
    (p : Q.Y.Perm (R.flatMap Q.labels ++ Q.radical)) :
    Q.Ready φ (f.charged (Q.z φ) S m b).walls.wt none [] L R := by
  refine ⟨h.distinct,by simp,h.same _ _ _ (Or.inl (by exact List.Subset.refl L)) h.sortedL,
    h.same _ _ _ (Or.inr (by exact List.Subset.refl R)) h.sortedR,C.cell h,by simp,?_⟩
  simpa [state,active] using p

include u in
theorem Cover.contract (C : Cover φ Q f S L R m b) (h : f.Chains S rank L R)
    (e : Q.Legal) (p : Q.Y.Perm (R.flatMap Q.labels ++ Q.radical)) :
    Q.total φ none [] L R = Q.cost φ none L R *
      CaseFlow.contract (Q.z φ) (L++R) (f.charged (Q.z φ) S m b).walls :=
  Record.record_contract u e _ (C.ready h p) (h.follows _ _ _ h.adjacentL)
    (h.follows _ _ _ h.adjacentR) (e.injective u)

include u in
theorem Cover.vertices (C : Cover φ Q f S L R m b) (h : f.Chains S rank L R)
    (e : Q.Legal) (p : Q.Y.Perm (R.flatMap Q.labels ++ Q.radical)) :
    ∃ c : ι → ℚ, (∀ i ∈ S, c i = f.c i) ∧ ({f with c} : Arrangement α ι K).Simple ∧
      Q.total φ none [] L R = Q.cost φ none L R *
        ({f with c} : Arrangement α ι K).capacity (Q.z φ) S m b (L++R) := by
  have nz := fun i g k => (C.localOrbit i g k).nonzero
  obtain ⟨c,r,s,t⟩ := h.capacity_run (Q.z φ) m b (e.injective u) nz
  refine ⟨c,r,s,?_⟩
  rw [t,(C.ready h p).total_eq u e]

/-- Complete a pair by billing the left radical against the entire right rectangle.
The additional factor includes the stopping weights and any common ordinary weights. -/
def Record.complete (Q : Record α) (L R : List α) (B : List ℤ) (stop : Form) :=
  Form.multiply (Q.path none [] L R * stop) Q.Y Q.Y B *
    Form.chern (L.flatMap Q.labels ++ B) Q.Y

include u in
theorem Record.complete_eq (B : List ℤ) (stop : Form)
    (t : ∀ x ∈ B, ∀ y ∈ Q.Y, (x+y).natAbs ≤ 256) :
    evalForm φ (Q.complete L R B stop) =
      Q.total φ none [] L R * evalForm φ stop * rectangle (behind φ) B Q.Y := by
  have w := on_stop φ u Q.Y B (Q.path none [] L R * stop) t
  rw [mul,mul] at w
  rw [complete,mul,Record.chern_add,mul_left_comm,w,total,mul]
  ring

include u in
theorem Cover.complete_vertices (C : Cover φ Q f S L R m b) (h : f.Chains S rank L R)
    (e : Q.Legal) (p : Q.Y.Perm (R.flatMap Q.labels ++ Q.radical))
    (B : List ℤ) (stop : Form) (t : ∀ x ∈ B, ∀ y ∈ Q.Y, (x+y).natAbs ≤ 256) :
    ∃ c : ι → ℚ, (∀ i ∈ S, c i = f.c i) ∧ ({f with c} : Arrangement α ι K).Simple ∧
      evalForm φ (Q.complete L R B stop) = Q.cost φ none L R *
        ({f with c} : Arrangement α ι K).capacity (Q.z φ) S m b (L++R) *
        evalForm φ stop * rectangle (behind φ) B Q.Y := by
  obtain ⟨c,r,s,v⟩ := C.vertices u h e p
  exact ⟨c,r,s,by rw [Record.complete_eq u B stop t,v]⟩

#print axioms Cover.contract
#print axioms Cover.complete_vertices

end Packed

end SP03.CaseFlow
end
