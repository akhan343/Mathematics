module
public import SP03.FanChoices

/-! Count choices of the neighbors of the first coordinate pair. -/
@[expose] public section
noncomputable section
namespace SP03.Fan
open Matrix PrimeLift PrimeFiber Matching

variable {m n l r : ℕ}

def Front (r n l : ℕ) :=
  ∀ d : Idx (r+1+n) → ℂ, AlgebraicIndependent ℚ d →
    ∃ X : Fin l → ComplexMat (r+1), ∃ Y : Fin l → ComplexMat n,
      Function.Injective (fun i => block (X i) (Y i)) ∧
      ∀ i, Good d (block (X i) (Y i)) ∧ Broad (X i)

abbrev Partners (r n : ℕ) := {s : Finset (Fin (n+r)) // s.card = r}
def includePair (s : Partners r n) (i : Fin r) :=
  ((Finset.equivFinOfCardEq s.property).symm i).val
def select (s : Partners r n) : Fin (r+1) → Fin (n+r+1) :=
  Fin.cases 0 fun i => (includePair s i).succ

theorem select_zero (s : Partners r n) : select s 0=0 := rfl
theorem select_succ (s : Partners r n) (i : Fin r) : select s i.succ=(includePair s i).succ := rfl
theorem select_inj (s : Partners r n) : Function.Injective (select s) := by
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · exact (Fin.succ_ne_zero _ h.symm).elim
  · exact (Fin.succ_ne_zero _ h).elim
  · apply congrArg Fin.succ
    exact (Finset.equivFinOfCardEq s.property).symm.injective
      (Subtype.ext (Fin.succ_injective _ h))

def Mark (s : Partners r n) (X : ComplexMat (n+r+1)) :=
  ∀ j : Fin (n+r), hit X 0 j.succ ↔ j ∈ s.val

theorem marked {s : Partners r n} {e : Fin (r+1+n) ≃ Fin (n+r+1)}
    (h : ∀ i, e (slot (r+1) n i) = select s i)
    {X : ComplexMat (r+1)} (a : Broad X) (Y : ComplexMat n) :
    Mark s (place e (block X Y)) := by
  intro j
  have u : e (slot (r+1) n 0) = 0 := h 0
  rw [← u]
  constructor
  · intro g
    obtain ⟨k,q⟩ := e.surjective j.succ
    rw [← q,place_hit] at g
    obtain ⟨i,rfl⟩ := only_inside _ _ _ _ g
    rw [h] at q
    cases i using Fin.cases with
    | zero => exact (Fin.succ_ne_zero _ q.symm).elim
    | succ i =>
      rw [select_succ,Fin.succ_inj] at q
      rw [← q]
      exact ((Finset.equivFinOfCardEq s.property).symm i).property
  · intro g
    obtain ⟨i,k⟩ := (Finset.equivFinOfCardEq s.property).symm.surjective ⟨j,g⟩
    have q : e (slot (r+1) n i.succ) = j.succ := by
      rw [h,select_succ,includePair,k]
    rw [← q,place_hit,inside]
    exact a i

theorem insert (hr : 0 < r) (t : Front r n l) (s : Partners r n) : offered 1 (n+r+1) l (Mark s) := by
  intro d a
  obtain ⟨e,b⟩ := Series.extend_finite (slot (r+1) n) (select s)
    (finSumFinEquiv.injective.comp Sum.inl_injective) (select_inj s) (finCongr (by omega))
  obtain ⟨X,Y,x,p⟩ := t _ (a.comp _ (both e).injective)
  refine ⟨_,(place e).injective.comp x,fun i => ?_⟩
  have k := marked b (p i).2 (Y i)
  let j := includePair s ⟨0,hr⟩
  exact ⟨place_good (p i).1,⟨0,j.succ,by simp,by simp,(k j).mpr
    ((Finset.equivFinOfCardEq s.property).symm ⟨0,hr⟩).property⟩,k⟩

theorem options_all (hr : 0 < r) (t : Front r n l) :
    offered 1 (n+r+1) ((n+r).choose r*l) (fun X => ∃ s : Partners r n, Mark s X) := by
  intro d a
  choose X x h using fun s => insert hr t s d a
  let A (i : Partners r n × Fin l) := X i.1 i.2
  have g : Function.Injective A := by
    rintro ⟨s,i⟩ ⟨r,j⟩ e
    change X s i=X r j at e
    have k := (h s i).2.2
    rw [e] at k
    obtain rfl : s=r := Subtype.ext (Finset.ext fun l => (k l).symm.trans ((h r j).2.2 l))
    exact Prod.ext rfl (x _ e)
  let v : Partners r n × Fin l ≃ Fin ((n+r).choose r*l) :=
    Fintype.equivFinOfCardEq (by simp [Partners,Fintype.card_finset_len])
  exact ⟨A ∘ v.symm,g.comp v.symm.injective,fun i =>
    ⟨(h _ _).1,(h _ _).2.1,(v.symm i).1,(h _ _).2.2⟩⟩

end SP03.Fan
