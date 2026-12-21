module
public import SP03.SteinField

/-! An exact check with one modulus and m²+1 residues over the normalized data field. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

open Module
abbrev Poly (m : ℕ) := MvPolynomial (Slot m) (Base m)
def substitute (p : Polynomial (Base m)) (w : Slot m → Polynomial (Base m)) :
    Poly m →ₐ[Base m] AdjoinRoot p :=
  MvPolynomial.aeval fun i => AdjoinRoot.mk p (w i)

def Test (p : Polynomial (Base m)) :=
  ∃ w : Slot m → Polynomial (Base m), ∀ i, substitute p w (symbolic m i)=0

def Certificate (p : Polynomial (Base m)) :=
  ∃ (w : Slot m → Polynomial (Base m)) (s : Poly m),
    (∀ i, substitute p w (symbolic m i)=0) ∧ substitute p w s=AdjoinRoot.root p

variable {p : Polynomial (Base m)}
def reduce {w : Slot m → Polynomial (Base m)} (z : ∀ i, substitute p w (symbolic m i)=0) :
    RingOf m →ₐ[Base m] AdjoinRoot p :=
  Ideal.Quotient.liftₐ _ (substitute p w) (by
    have l : ideal m ≤ RingHom.ker (substitute p w) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact z i
    exact fun _ t => l t)

theorem Test.dvd (h : Test p) : edDegree m ∣ p.natDegree := by
  by_cases t : p=0
  · simp [t]
  obtain ⟨w,z⟩ := h
  have k := degree_dvd (reduce z)
  rwa [(AdjoinRoot.powerBasis t).finrank,AdjoinRoot.powerBasis_dim] at k

theorem Certificate.exact (h : Certificate p) (pos : 0 < p.natDegree) :
    GenericCount m p.natDegree := by
  obtain ⟨w,s,z,v⟩ := h
  apply generic_iff_degree.mpr
  refine le_antisymm (Nat.le_of_dvd pos (Test.dvd (p:=p) ⟨w,z⟩)) ?_
  let f := reduce z
  have e : f (π m s) = AdjoinRoot.root p := v
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨Polynomial.aeval (π m s) q,?_⟩
    rw [← Polynomial.aeval_algHom_apply,e,AdjoinRoot.aeval_eq]
  have := finite_symbolic m
  have d := LinearMap.finrank_le_finrank_of_surjective (f:=f.toLinearMap) sur
  have n : p≠0 := Polynomial.ne_zero_of_natDegree_gt pos
  rw [(AdjoinRoot.powerBasis n).finrank,AdjoinRoot.powerBasis_dim,symbolic_dimension] at d
  exact d

theorem primitive (m : ℕ) :
    ∃ y : RingOf m, (minpoly (Base m) y).natDegree=finrank (Base m) (RingOf m) := by
  let := (field m).toField
  have := finite_symbolic m
  let b := Field.powerBasisOfFiniteOfSeparable (Base m) (RingOf m)
  exact ⟨b.gen,b.natDegree_minpoly.trans b.finrank.symm⟩

theorem witness (m : ℕ) :
    ∃ p : Polynomial (Base m), Certificate p ∧ p.natDegree=edDegree m := by
  have := finite_symbolic m
  obtain ⟨y,h⟩ := primitive m
  obtain ⟨e,k⟩ := present_of_degree y h
  let p := minpoly (Base m) y
  let j := Ideal.Quotient.mkₐ (Base m) (ideal m)
  obtain ⟨s,hs⟩ := Ideal.Quotient.mkₐ_surjective (Base m) (ideal m) y
  let f := e.toAlgHom.comp j
  choose w t using fun i => AdjoinRoot.mk_surjective (f (MvPolynomial.X i))
  have l : substitute p w=f := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [substitute,MvPolynomial.aeval_X]
    exact t i
  refine ⟨p,⟨w,s,?_,?_⟩,h.trans (symbolic_dimension m)⟩
  · intro i
    have u : j (symbolic m i)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
    rw [l,show f=_ from rfl,AlgHom.comp_apply,u,map_zero]
  · rw [l,show f=_ from rfl,AlgHom.comp_apply,show j s=y from hs]
    exact k

theorem criterion (m n : ℕ) : GenericCount m n ↔ ∃ p : Polynomial (Base m),
    0 < p.natDegree ∧ p.natDegree=n ∧ Certificate p := by
  constructor
  · intro h
    obtain ⟨p,c,d⟩ := witness m
    exact ⟨p,(degree_bounds m).1.trans_eq d.symm,d.trans (generic_iff_degree.mp h),c⟩
  · rintro ⟨p,t,rfl,c⟩
    exact c.exact t

theorem rank_four_test {q : Polynomial (Base 4)} (t : Test q) (h : q.natDegree=31392) :
    ¬ GenericCount 4 65664 := by
  intro g
  have v := t.dvd
  rw [generic_iff_degree.mp g,h] at v
  exact (by decide : ¬ (65664:ℕ) ∣ 31392) v

end SP03.Stein
