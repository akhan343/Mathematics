module
public import SP03.CaseFlowSum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

/-! Finite affine arrangements. A vertex is specified by all equations tight at it.
Rigidity means uniqueness of the potentials up to translation. -/
@[expose] public section
noncomputable section
namespace SP03.CaseFlow
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {α ι K : Type*} [Field K]

/-- Equation `u a - u b = c` with independent side weights. -/
structure Arrangement (α ι K : Type*) where
  edges : Finset ι
  a : ι → α
  b : ι → α
  c : ι → ℚ
  lo : ι → K
  hi : ι → K

namespace Arrangement

variable [DecidableEq α] [DecidableEq ι] {f : Arrangement α ι K} {x y : α} {i j : ι}
    {l : List α} {P Q : α → ℚ} {t : Finset ι}

def Valid (f : Arrangement α ι K) (l : List α) : Prop :=
  ∀ i ∈ f.edges, f.a i ∈ l ∧ f.b i ∈ l ∧ f.a i ≠ f.b i

def slack (f : Arrangement α ι K) (P : α → ℚ) (i : ι) := P (f.a i) - P (f.b i) - f.c i

def tight (f : Arrangement α ι K) (P : α → ℚ) := f.edges.filter fun i => f.slack P i = 0

/-- Linear independence of the walls through each point, in surjectivity form. -/
def Simple (f : Arrangement α ι K) : Prop :=
  ∀ (P : α → ℚ) (r : ι → ℚ), ∃ u : α → ℚ, ∀ i ∈ f.tight P, u (f.a i)-u (f.b i)=r i

def Rigid (f : Arrangement α ι K) (l : List α) (t : Finset ι) : Prop :=
  ∀ u : α → ℚ, (∀ i ∈ t, u (f.a i)=u (f.b i)) → ∀ a ∈ l, ∀ b ∈ l, u a = u b

def Realized (f : Arrangement α ι K) (t : Finset ι) := ∃ P, f.tight P=t

def vertices (f : Arrangement α ι K) (l : List α) : Finset (Finset ι) := by
  classical
  exact f.edges.powerset.filter fun t => f.Rigid l t ∧ f.Realized t

theorem mem_vertices : t ∈ f.vertices l ↔ f.Rigid l t ∧ f.Realized t := by
  classical
  rw [vertices,mem_filter,mem_powerset,and_iff_right_of_imp]
  rintro ⟨_,P,rfl⟩
  exact filter_subset _ _

def point (f : Arrangement α ι K) (t : Finset ι) :=
  Classical.epsilon fun P => f.tight P=t

theorem point_spec (v : t ∈ f.vertices l) : f.tight (f.point t)=t :=
  Classical.epsilon_spec (mem_vertices.mp v).2

theorem Rigid.unique (r : f.Rigid l t) (v : f.Valid l) (p : f.tight P=t)
    (q : f.tight Q=t) (i : ι) (e : i ∈ f.edges) : f.slack P i = f.slack Q i := by
  have h (j : ι) (m : j ∈ t) : (P-Q) (f.a j)=(P-Q) (f.b j) := by
    have a := (mem_filter.mp (show j ∈ f.tight P from p.symm ▸ m)).2
    have b := (mem_filter.mp (show j ∈ f.tight Q from q.symm ▸ m)).2
    simp only [Pi.sub_apply, slack] at *
    linarith
  have z := r _ h _ (v i e).1 _ (v i e).2.1
  simp only [Pi.sub_apply, slack] at z ⊢
  linarith

def side (f : Arrangement α ι K) (x : α) (i : ι) :=
  if f.a i=x then f.lo i else f.hi i

def other (f : Arrangement α ι K) (x : α) (i : ι) :=
  if f.a i=x then f.b i else f.a i

def offset (f : Arrangement α ι K) (x : α) (i : ι) :=
  if f.a i=x then f.c i else -f.c i

def Parallel (f : Arrangement α ι K) (x y : α) (i : ι) : Prop :=
  f.a i=x ∧ f.b i=y ∨ f.a i=y ∧ f.b i=x

instance (f : Arrangement α ι K) (x y : α) (i : ι) : Decidable (f.Parallel x y i) := by
  unfold Parallel
  infer_instance

def bunch (f : Arrangement α ι K) (x y : α) :=
  f.edges.filter fun i => f.Parallel x y i

theorem mem_bunch : i ∈ f.bunch x y ↔ i ∈ f.edges ∧ f.Parallel x y i := mem_filter

theorem symm (f : Arrangement α ι K) (x y : α) : f.bunch x y=f.bunch y x := by
  ext i
  simp only [mem_bunch,Parallel,or_comm]

theorem Parallel.other (h : f.Parallel x y i) : f.other x i=y := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · simp [Arrangement.other,a,b]
  by_cases u : y=x <;> simp [Arrangement.other,a,b,u]

theorem Parallel.zero (h : f.Parallel x y i) (n : x ≠ y) :
    f.slack P i=0 ↔ P x-P y=f.offset x i := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · simp [slack,offset,a,b,sub_eq_zero]
  · simp only [slack,offset,a,b,ite_eq_right n.symm]
    constructor <;> intro g <;> linarith

theorem Simple.distinct (s : f.Simple) (n : x ≠ y) :
    Set.InjOn (f.offset x) (f.bunch x y) := by
  intro i h j k v
  obtain ⟨e,b⟩ := mem_bunch.mp h
  obtain ⟨r,g⟩ := mem_bunch.mp k
  let P := fun a => if a=x then f.offset x i else 0
  have d : P x-P y=f.offset x i := by simp [P,n.symm]
  have q : i ∈ f.tight P := mem_filter.mpr ⟨e,(b.zero n).mpr d⟩
  have w : j ∈ f.tight P := mem_filter.mpr ⟨r,(g.zero n).mpr (d.trans v)⟩
  by_contra u
  obtain ⟨A,m⟩ := s P (fun a => if a=i then 1 else 0)
  have z := m i q
  have t := m j w
  simp only [ite_true,ite_eq_right (Ne.symm u)] at z t
  obtain (⟨a,b⟩|⟨a,b⟩) := b <;> obtain (⟨c,d⟩|⟨c,d⟩) := g <;>
    rw [a,b] at z <;> rw [c,d] at t <;> linarith

end Arrangement

end SP03.CaseFlow
end
