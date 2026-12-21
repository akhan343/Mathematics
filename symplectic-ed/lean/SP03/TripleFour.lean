module
public import SP03.TripleSupply

/-! Three choices of the missing neighbor in rank four. These triple
families cross the cut 1+3, and their two edges distinguish them
from every matching that crosses it. -/
@[expose] public section
noncomputable section
namespace SP03.Triple
open Matrix PrimeLift PrimeFiber Matching

def relabel (j : Fin 3) : Fin (1+3) ≃ Fin 4 :=
  (Equiv.swap 0 1).trans (Equiv.swap 1 j.succ)
def Missing (j : Fin 3) (X : ComplexMat 4) := ∀ l : Fin 3, hit X 0 l.succ ↔ l ≠ j

theorem pattern (j : Fin 3) (X : ComplexMat 1) {Y : ComplexMat 3} (h : Broad Y) :
    Missing j (place (relabel j) (block X Y)) := by
  have a : ∀ j, relabel j ((0 : Fin 3).natAdd 1)=0 := by decide +kernel
  have b : ∀ j, relabel j (slot 1 3 0)=j.succ := by decide +kernel
  have o : ∀ j i : Fin 3, i ≠ j → ∃ k : Fin 2, relabel j (k.succ.natAdd 1) = i.succ :=
    by decide +kernel
  intro l
  rw [← a j]
  constructor
  · rintro e rfl
    rw [← b,place_hit] at e
    change block X Y (right 1 3 (.inl 0)) (left 1 3 (.inl 0)) ≠ 0 ∨
      block X Y (right 1 3 (.inl 0)) (left 1 3 (.inr 0)) ≠ 0 at e
    rcases e with e|e
    · exact e (block_apply X Y (.inr (.inl 0)) (.inl (.inl 0)))
    · exact e (block_apply X Y (.inr (.inl 0)) (.inl (.inr 0)))
  · intro ne
    obtain ⟨i,t⟩ := o j l ne
    rw [← t,place_hit,tail_hit]
    exact h i

theorem others : ∀ j : Fin 3, ∃ a b : Fin 3, a ≠ j ∧ b ≠ j ∧ a ≠ b := by decide +kernel
def Family (n : ℕ) := ∀ {d : D}, AlgebraicIndependent ℚ d →
  ∃ Z : Fin n → ComplexMat 3, Function.Injective Z ∧ ∀ i, Good d (Z i) ∧ Broad (Z i)

theorem attach {n : ℕ} (s : Family n) (j : Fin 3) : offered 1 4 (4*n) (Missing j) := by
  intro d a
  let e := relabel j
  have u := a.comp _ (both e).injective
  obtain ⟨X,x,z⟩ := tiles_one _ (u.comp (left 1 3) ((mergeIdx 1 3).injective.comp Sum.inl_injective))
  obtain ⟨Y,y,g⟩ := s (u.comp (right 1 3) ((mergeIdx 1 3).injective.comp Sum.inr_injective))
  let E := (finProdFinEquiv (m:=4) (n:=n)).symm
  refine ⟨fun l => place e (block (X (E l).1) (Y (E l).2)),?_,?_⟩
  · intro l i h
    obtain ⟨v,q⟩ := block_inj.mp ((place e).injective h)
    exact E.injective (Prod.ext (x v) (y q))
  intro i
  obtain ⟨c,o,_⟩ := z (E i).1
  obtain ⟨b,h⟩ := g (E i).2
  have v := pattern j (X (E i).1) h
  obtain ⟨l,_,p,_⟩ := others j
  exact ⟨place_good (join u c b o),⟨0,l.succ,by decide,by simp,(v l).mpr p⟩,v⟩

theorem new_family (j : Fin 3) : offered 1 4 1280 (Missing j) := attach (n:=320) supply j

theorem positions {n : ℕ} (s : Family n) :
    offered 1 4 (3*(4*n)) (fun X => ∃ j, Missing j X) := by
  intro d a
  choose X x f using fun i => attach s i d a
  let A (i : Fin 3 × Fin (4*n)) := X i.1 i.2
  have h : Function.Injective A := by
    rintro ⟨i,l⟩ ⟨j,v⟩ e
    change X i l=X j v at e
    have t := (f i l).2.2 i
    rw [e,(f j v).2.2 i] at t
    obtain rfl : i=j := by by_contra n; exact (t.mp n) rfl
    exact Prod.ext rfl (x _ e)
  let v := (finProdFinEquiv (m:=3) (n:=4*n)).symm
  exact ⟨A ∘ v,h.comp v.injective,fun i => ⟨(f _ _).1,(f _ _).2.1,(v i).1,(f _ _).2.2⟩⟩

theorem together : offered 1 4 3840 (fun X => ∃ j, Missing j X) := positions (n:=320) supply

theorem cross {n : ℕ} (s : Family n) : bridges 1 4 (576+3*(4*n)) := by
  refine forget (combine (away (m:=2) 1 2 (by decide) (by decide)) (positions s) ?_)
  rintro X ⟨i,t⟩ ⟨j,v⟩
  obtain ⟨a,b,f,g,z⟩ := others j
  exact two_hits (i:=0) rfl (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) (Fin.succ_injective _ |>.ne z)
    ((v a).mpr f) ((v b).mpr g) t

theorem four_cross : bridges 1 4 4416 := cross (n:=320) supply

theorem rank_four_step : 4*edDegree 3+4416 ≤ edDegree 4 := count_bridges (n:=2) four_cross
theorem rank_four : 6336 ≤ edDegree 4 := by
  have := rank_three
  have := rank_four_step
  omega
theorem bounds {d e : ℕ} (s : GenericCount 3 d) (t : GenericCount 4 e) :
    480 ≤ d ∧ 4*d+4416 ≤ e ∧ 6336 ≤ e := by
  rw [← generic_iff_degree.mp s,← generic_iff_degree.mp t]
  exact ⟨rank_three,rank_four_step,rank_four⟩

end SP03.Triple
