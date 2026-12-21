module
public import SP03.FlowTreeScale

/-! Applying the square and two-cycle identities with the multiplicity of every tensor entry. -/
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

/-- The coordinate weights of one private orbit with its atom, density and rate.
A fixed coordinate is counted once even though its capacity scale is doubled. -/
inductive Orbit : Multiset K → K → K → K → Prop where
  | fixed (x : K) (p : 1+x ≠ 0) :
      Orbit ({x} : Multiset K) 1 2 (2*(-1-x))
  | pair (x y : K) (p : 1+x ≠ 0) (q : 1+y ≠ 0) (r : (-1-x)+(-1-y) ≠ 0) :
      Orbit (x ::ₘ {y}) (1+1/(-1-x)+1/(-1-y)) (1/(-1-x)+1/(-1-y)) ((-1-x)+(-1-y))

def forwardWeight (_ : K) : K := -1
def backwardWeight (x : K) : K := x/(1+x)

variable [CharZero K]

theorem private_ne {x : K} (p : 1+x ≠ 0) : -1-x ≠ 0 := by
  rw [show -1-x= -(1+x) by ring]
  exact neg_ne_zero.mpr p

theorem Orbit.nonzero {c : Multiset K} {m b r : K} (a : Orbit c m b r) : r ≠ 0 := by
  cases a with
  | fixed x p => exact mul_ne_zero (by norm_num) (private_ne p)
  | pair _ _ _ _ r => exact r

theorem Orbit.weights {c : Multiset K} {m b r : K} (a : Orbit c m b r) :
    (m-b,m+b/r) = ((c.map forwardWeight).prod,(c.map backwardWeight).prod) := by
  change arc m b r=_
  cases a with
  | fixed x p =>
    rw [square _ (private_ne p) (by norm_num),radical _ p]
    simp [forwardWeight,backwardWeight]
  | pair x y p q r =>
    rw [paired _ _ (private_ne p) (private_ne q) r,radical _ p,radical _ q]
    simp [forwardWeight,backwardWeight]

theorem collect (F : K → K) (P : ι → Multiset K) (I : Finset ι) :
    (∏ i ∈ I, ((P i).map F).prod) = ((∑ i ∈ I, P i).map F).prod := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I d ih => rw [prod_insert d,sum_insert d,Multiset.map_add,Multiset.prod_add,ih]

def entries (A B : List ℤ) : Multiset K :=
  ↑(A.flatMap (fun x => B.map (fun y => weight φ (x+y))))

theorem entry_prod (A B : List ℤ) (F : K → K) :
    ((entries φ A B).map F).prod =
      rectangle (fun x y => F (weight φ (x+y))) A B := by
  induction A with
  | nil => simp [entries,rectangle]
  | cons x A ih =>
    rw [rectangle_cons,← ih]
    simp [entries,Function.comp_def]

variable [DecidableEq α] [DecidableEq ι]
    {Q : Record α} {f : Arrangement α ι K} {L R : List α} {S : Finset ι}
    {rank : α → ℕ} {m b : ι → K}

/-- An explicit decomposition of the tensor coordinates, with multiplicities.
Lists of weights may have repeated values. Empty cells give empty sums. -/
structure Cover (Q : Record α) (f : Arrangement α ι K) (S : Finset ι)
    (L R : List α) (m b : ι → K) where
  parts : ι → Multiset K
  decompose : ∀ x ∈ L, ∀ y ∈ R, ∑ i ∈ f.bunch x y, parts i =
    entries φ (Q.labels x) (Q.labels y)
  localOrbit : ∀ i ∈ f.edges, i ∉ S → Orbit (parts i) (m i) (b i) (f.rate (Q.z φ) i)

variable {φ}

theorem Cover.cell (C : Cover φ Q f S L R m b) (h : f.Chains S rank L R)
    (x : α) (l : x ∈ L) (y : α) (r : y ∈ R) :
    cells φ Q.labels (f.charged (Q.z φ) S m b).walls.wt x y := by
  have p := h.cross_factors (Q.z φ) m b l r
  have e (i) (t : i ∈ f.bunch x y) :=
    (C.localOrbit _ (Arrangement.mem_bunch.mp t).1 (h.oriented l r t).1).weights
  rw [cells,p.1,p.2]
  constructor
  · have a := prod_congr (s₁:=f.bunch x y) rfl (fun i t => congrArg Prod.fst (e i t))
    simp only at a
    rw [a,collect,C.decompose _ l _ r,entry_prod]
    rfl
  have a := prod_congr (s₁:=f.bunch x y) rfl (fun i t => congrArg Prod.snd (e i t))
  simp only at a
  rw [a,collect,C.decompose _ l _ r,entry_prod]
  rfl

end Packed

end SP03.CaseFlow
end
