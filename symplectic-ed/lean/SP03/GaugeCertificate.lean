module
public import SP03.GaugePrimitive
public import SP03.GaugeBound

/-! A certificate with 2r²+1 residue classes. The reduced equations
alone give divisibility. One more scalar identity gives exactness. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge
open Matrix
variable {m r : ℕ}

open Module
variable {h : r ≤ m} {p : Polynomial (DataField m)}

theorem divides {B : Type} [CommRing B] [Algebra (DataField m) B]
    (f : AlgebraOf h →ₐ[DataField m] B) :
    centreCount m r ∣ finrank (DataField m) B := by
  have : Fact (Irreducible (eliminant h)) := ⟨(primitive h).1⟩
  obtain ⟨e,_⟩ := presentation h
  let g := f.comp e.symm.toAlgHom
  let := g.toRingHom.toAlgebra
  have : IsScalarTower (DataField m) (AdjoinRoot (eliminant h)) B :=
    IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have k := finrank_mul_finrank (DataField m) (AdjoinRoot (eliminant h)) B
  rw [(AdjoinRoot.powerBasis (primitive h).1.ne_zero).finrank,AdjoinRoot.powerBasis_dim,
    (primitive h).2] at k
  exact ⟨_,k.symm⟩

def substitute (p : Polynomial (DataField m)) (w : Slot r → Polynomial (DataField m)) :
    MvPolynomial (Slot r) (DataField m) →ₐ[DataField m] AdjoinRoot p :=
  MvPolynomial.aeval fun i => AdjoinRoot.mk p (w i)

def Test (h : r ≤ m) (p : Polynomial (DataField m)) :=
  ∃ w : Slot r → Polynomial (DataField m),
    ∀ i, substitute p w (genericRows h i)=0

def Certificate (h : r ≤ m) (p : Polynomial (DataField m)) :=
  ∃ w : Slot r → Polynomial (DataField m),
    (∀ i, substitute p w (genericRows h i)=0) ∧
    substitute p w (scorePoly m r) = AdjoinRoot.root p

def subHom {w : Slot r → Polynomial (DataField m)}
    (z : ∀ i, substitute p w (genericRows h i)=0) :
    AlgebraOf h →ₐ[DataField m] AdjoinRoot p :=
  Ideal.Quotient.liftₐ _ (substitute p w) (by
    have l : Ideal.span (Set.range (genericRows h)) ≤ RingHom.ker (substitute p w) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact z i
    exact fun _ t => l t)

theorem Test.dvd (t : Test h p) : centreCount m r ∣ p.natDegree := by
  by_cases n : p=0
  · simp [n]
  obtain ⟨_,z⟩ := t
  have k := divides (subHom z)
  rwa [(AdjoinRoot.powerBasis n).finrank,AdjoinRoot.powerBasis_dim] at k

theorem Certificate.exact (t : Certificate h p) (pos : 0 < p.natDegree) :
    centreCount m r=p.natDegree := by
  obtain ⟨w,z,s⟩ := t
  refine le_antisymm (Nat.le_of_dvd pos (Test.dvd (h:=h) ⟨w,z⟩)) ?_
  let f := subHom z
  have e : f (score h) = AdjoinRoot.root p := s
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨Polynomial.aeval (score h) q,?_⟩
    rw [← Polynomial.aeval_algHom_apply,e,AdjoinRoot.aeval_eq]
  have := finite_algebra h
  have d := LinearMap.finrank_le_finrank_of_surjective (f:=f.toLinearMap) sur
  have n : p ≠ 0 := by intro k; simp [k] at pos
  rw [(AdjoinRoot.powerBasis n).finrank,AdjoinRoot.powerBasis_dim] at d
  exact d.trans (dimension_eq h).le

theorem witness (h : r ≤ m) : Certificate h (eliminant h) := by
  obtain ⟨e,k⟩ := presentation h
  let I := Ideal.span (Set.range (genericRows h))
  let π := Ideal.Quotient.mkₐ (DataField m) I
  let f := e.toAlgHom.comp π
  choose w b using fun i => AdjoinRoot.mk_surjective (f (MvPolynomial.X i))
  have act : substitute (eliminant h) w = f := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [substitute,MvPolynomial.aeval_X]
    exact b i
  refine ⟨w,?_,?_⟩
  · intro i
    have z : π (genericRows h i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
    rw [act,show f = _ from rfl,AlgHom.comp_apply,z,map_zero]
  · rw [act]
    exact k

theorem criterion (h : r ≤ m) (d : ℕ) :
    centreCount m r=d ↔ ∃ p : Polynomial (DataField m),
      0 < p.natDegree ∧ p.natDegree=d ∧ Certificate h p := by
  constructor
  · intro k
    have v := (primitive h).2
    exact ⟨_,(centre_positive h).trans_eq v.symm,v.trans k,witness h⟩
  · rintro ⟨p,u,rfl,t⟩
    exact t.exact u

theorem four_exact (d : ℕ) :
    GenericCount 4 d ↔ ∃ p q s : Polynomial (DataField 4),
    0 < p.natDegree ∧ 0 < q.natDegree ∧ 0 < s.natDegree ∧
    Certificate (show 2 ≤ 4 by decide) p ∧ Certificate (show 3 ≤ 4 by decide) q ∧
    Certificate (show 4 ≤ 4 by decide) s ∧
    d=80+4*p.natDegree+2*q.natDegree+s.natDegree := by
  rw [rank_four_centres]
  constructor
  · intro t
    obtain ⟨p,x,b,u⟩ := (criterion (show 2 ≤ 4 by decide) _).mp rfl
    obtain ⟨q,y,c,v⟩ := (criterion (show 3 ≤ 4 by decide) _).mp rfl
    obtain ⟨s,z,e,w⟩ := (criterion (show 4 ≤ 4 by decide) _).mp rfl
    exact ⟨p,q,s,x,y,z,u,v,w,by rwa [b,c,e]⟩
  · rintro ⟨p,q,s,x,y,z,u,v,w,t⟩
    rwa [u.exact x,v.exact y,w.exact z]

end SP03.Series.Gauge
end
