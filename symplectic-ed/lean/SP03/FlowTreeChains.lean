module
public import SP03.FlowTreeWalk
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! The two-chain affine arrangement, its zero reverse factors, and the two cross-chain interactions. -/
@[expose] public section
noncomputable section
namespace SP03.CaseFlow
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {α ι K : Type*} [Field K]

namespace Arrangement
open Traversal

variable [DecidableEq α] [DecidableEq ι] {f : Arrangement α ι K} {i : ι} {S : Finset ι} {rank : α → ℕ} {a b x : α} {L R V W : List α}


/-- Only private paths go between the two chains. Rank strictly increases on each chain,
and each adjacent step is imposed by one of the designated order inequalities. -/
structure Chains (f : Arrangement α ι K) (S : Finset ι) (rank : α → ℕ) (L R : List α) : Prop where
  distinct : (L ++ R).Nodup
  valid : f.Valid (L ++ R)
  order : S ⊆ f.edges
  forest : Set.InjOn f.b S
  increasing : ∀ i ∈ S, rank (f.a i) < rank (f.b i)
  adjacentL : L.IsChain (fun a b => ∃ i ∈ S, f.a i=a ∧ f.b i=b)
  adjacentR : R.IsChain (fun a b => ∃ i ∈ S, f.a i=a ∧ f.b i=b)
  sortedL : L.Pairwise (fun a b => rank a < rank b)
  sortedR : R.Pairwise (fun a b => rank a < rank b)
  internal : ∀ i ∈ S, (f.a i ∈ L ∧ f.b i ∈ L) ∨ (f.a i ∈ R ∧ f.b i ∈ R)
  cross : ∀ i ∈ f.edges, i ∉ S → f.a i ∈ L ∧ f.b i ∈ R

namespace Chains

variable (h : f.Chains S rank L R) (z : α → K) (m b : ι → K)
include h

theorem follows (t : V.IsChain (fun a b => ∃ i ∈ S, f.a i=a ∧ f.b i=b)) :
    follow (f.charged z S m b).walls.wt V := by
  apply t.imp
  rintro x y ⟨i,p,rfl,rfl⟩
  have d := (h.valid i (h.order p)).2.2
  rw [walls_wt,mass]
  apply prod_eq_zero (i:=i)
  · exact mem_bunch.mpr ⟨h.order p,Or.inr ⟨rfl,rfl⟩⟩
  simp [side,charged,p,d]

theorem same (subset : V ⊆ L ∨ V ⊆ R)
    (t : V.Pairwise (fun a b => rank a < rank b)) :
    V.Pairwise (fun x y => (f.charged z S m b).walls.wt x y=1) := by
  have d {x y : α} (p : x ∈ L) (q : y ∈ R) := (List.nodup_append.mp h.distinct).2.2 x p y q
  apply t.imp_of_mem
  intro x y p q r
  rw [walls_wt,mass]
  refine prod_eq_one ?_
  intro i g
  obtain ⟨e,u⟩ : i ∈ f.edges ∧ f.Parallel x y i := mem_bunch.mp g
  have k : i ∈ S := by
    by_contra k
    obtain ⟨a,b⟩ := h.cross i e k
    rcases u with ⟨u,w⟩|⟨u,w⟩ <;> subst x <;> subst y <;> rcases subset with l|l
    · exact d (l q) b rfl
    · exact d a (l p) rfl
    · exact d (l p) b rfl
    · exact d a (l q) rfl
  rcases u with ⟨u,_⟩|⟨u,w⟩
  · simp [side,charged,u,k]
  subst x
  subst y
  exact (Nat.lt_asymm r (h.increasing i k)).elim

theorem oriented {x y : α} (l : x ∈ L) (r : y ∈ R) (p : i ∈ f.bunch x y) :
    i ∉ S ∧ f.a i = x ∧ f.b i = y := by
  obtain ⟨e,u⟩ := mem_bunch.mp p
  have d {x y : α} (p : x ∈ L) (q : y ∈ R) := (List.nodup_append.mp h.distinct).2.2 x p y q
  have g : i ∉ S := by
    intro k
    rcases u with ⟨u,w⟩|⟨u,w⟩ <;> subst x <;> subst y <;> rcases h.internal i k with t|t
    · exact d t.2 r rfl
    · exact d l t.1 rfl
    · exact d t.1 r rfl
    · exact d l t.2 rfl
  exact ⟨g,u.resolve_right (fun v => d (h.cross i e g).1 r v.1)⟩

theorem cross_factors {x y : α} (l : x ∈ L) (r : y ∈ R) :
    (f.charged z S m b).walls.wt x y = (∏ i ∈ f.bunch x y, (m i-b i)) ∧
    (f.charged z S m b).walls.wt y x = (∏ i ∈ f.bunch x y, (m i+b i/f.rate z i)) := by
  rw [walls_wt,walls_wt,mass,mass,symm _ y x]
  have d : x ≠ y := (List.nodup_append.mp h.distinct).2.2 x l y r
  constructor <;> refine prod_congr rfl ?_ <;> intro i e <;>
    obtain ⟨k,j,_⟩ := h.oriented l r e <;> simp [side,charged,k,j,d]

theorem capacity_run (u : Function.Injective z) (r : ∀ i ∈ f.edges, i ∉ S → f.rate z i ≠ 0) :
    ∃ c : ι → ℚ, (∀ i ∈ S, c i=f.c i) ∧ ({f with c} : Arrangement α ι K).Simple ∧
      ({f with c} : Arrangement α ι K).capacity z S m b (L++R) =
        run z (f.charged z S m b).walls.wt none [] L R := by
  obtain ⟨c,v,g,_,e⟩ := capacity_formula z u h.valid h.distinct S h.order rank h.forest h.increasing m b r
  exact ⟨c,v,g,e.trans (run_contract _ _ (h.follows z m b h.adjacentL)
    (h.follows z m b h.adjacentR) h.distinct u).symm⟩

end Chains

end Arrangement

end SP03.CaseFlow
end
