module
public import SP03.ScalarCentre
public import SP03.FirstEliminant

/-! Necessity of the quotient test, uniqueness under monic normalization,
and the first explicit factor in every positive ambient rank. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Polynomial
variable {m r d : ℕ} {p : Polynomial (DataField m)} {U Z : ComplexMat m}

theorem scalar_at_zero [Algebra (DataField m) ℂ]
    (a : AlgebraicIndependent ℚ (flat U))
    (g : ∀ i, algebraMap (DataField m) ℂ (dataVar m i)=flat U i)
    (c : central U Z) (s : Z.rank=r) (k : Irreducible p)
    (e : p.eval₂ (algebraMap (DataField m) ℂ) (value U Z)=0) : CentreCheck m r p := by
  let i : Fact (Irreducible p) := ⟨k⟩
  let f := AdjoinRoot.lift (algebraMap (DataField m) ℂ) _ e
  have h := coordinates_lift a _ g (central_hasEnvelope c) i e
  let W : Mat m (AdjoinRoot p) := of fun j l => coordinates p (j,l)
  have w : f.mapMatrix W=Z := Matrix.ext fun j l => h (j,l)
  obtain ⟨D,b⟩ := inner_inverse W
  have l : Z*f.mapMatrix D*Z=Z := by rw [← w,← map_mul,← map_mul,b]
  let P := f.mapMatrix D*Z
  have sq : P*P=P := by unfold P; rw [Matrix.mul_assoc,← Matrix.mul_assoc Z,l]
  have rk : P.rank=r := by
    rw [← s]
    exact le_antisymm (rank_mul_le_right _ _) ((show Z.rank=(Z*P).rank by
      rw [show P=_ from rfl,← Matrix.mul_assoc,l]).le.trans (rank_mul_le_right _ _))
  have tr : P.trace=(r:ℂ) := by rw [trace_projection _ sq,rk]
  have t := (read_packed g e Z h D r).mpr ⟨⟨c,l,tr⟩,rfl⟩
  exact ⟨k.natDegree_pos,k.separable,D,fun y hy => f.injective
    ((t.1 y hy).trans (map_zero f).symm), f.injective (t.2.trans (AdjoinRoot.lift_root e).symm)⟩

theorem centre_complete (h : r ≤ m) (hp : p.Monic)
    (t : centreRelation (genericMatrix m) r p) (d : p.natDegree=centreCount m r) :
    Irreducible p ∧ CentreCheck m r p := by
  obtain ⟨V,a,_⟩ := witnesses m
  obtain ⟨φ,g⟩ := embed_data a
  let := φ.toAlgebra
  obtain ⟨⟨Y,c,s⟩⟩ := centre_nonempty a h
  have l := (relation_at_one a g c s p).mp t
  rw [Polynomial.IsRoot.def,eval_map] at l
  have b := centre_minpoly a g c s
  have u := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (integral_value a g c))
    hp (minpoly.dvd _ _ l) (d.trans b.2.symm).le
  have i : Irreducible p := u.symm ▸ b.1
  exact ⟨i,scalar_at_zero a g c s i l⟩

theorem scalar_exists (h : r ≤ m) : ∃ p : Polynomial (DataField m),
    p.Monic ∧ CentreCheck m r p ∧ p.natDegree=centreCount m r := by
  obtain ⟨V,a,_⟩ := witnesses m
  obtain ⟨φ,g⟩ := embed_data a
  let := φ.toAlgebra
  obtain ⟨⟨Y,c,s⟩⟩ := centre_nonempty a h
  have b := centre_minpoly a g c s
  exact ⟨_,minpoly.monic (integral_value a g c),
    scalar_at_zero a g c s b.1 (minpoly.aeval _ _),b.2⟩

theorem centre_scalar (h : r ≤ m) :
    centreCount m r=d ↔ ∃ p : Polynomial (DataField m), p.Monic ∧
      CentreCheck m r p ∧ p.natDegree=d :=
  ⟨fun q => q ▸ scalar_exists h,fun ⟨_,_,c,e⟩ => (centre_sound c).trans e⟩

theorem scalar_unique [Algebra (DataField m) ℂ]
    (a : AlgebraicIndependent ℚ (flat U))
    (g : ∀ i, algebraMap (DataField m) ℂ (dataVar m i)=flat U i)
    (z : Centre U r) (hp : p.Monic) (c : CentreCheck m r p) :
    p=minpoly (DataField m) (value U z.val) := by
  have b := centre_minpoly a g z.property.1 z.property.2
  have l := (scalar_bijection a g c _).mpr
    ⟨z,rfl,fun y e => Subtype.ext (centre_value_injective a y.property.1 z.property.1 e)⟩
  rw [Polynomial.IsRoot.def,eval_map] at l
  exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (integral_value a g z.property.1))
    hp (minpoly.dvd _ _ l) ((centre_sound c).symm.trans b.2.symm).le

theorem first_scalar (h : 1 ≤ m) :
    Irreducible (shiftedGram (genericMatrix m)).charpoly ∧
    CentreCheck m 1 (shiftedGram (genericMatrix m)).charpoly :=
  centre_complete h (charpoly_monic _) (first_eliminant m).1.2 (first_eliminant m).2

theorem rank_four_scalar (d : ℕ) : GenericCount 4 d ↔
    ∃ p q w : Polynomial (DataField 4), CentreCheck 4 2 p ∧ CentreCheck 4 3 q ∧
      CentreCheck 4 4 w ∧ d=80+4*p.natDegree+2*q.natDegree+w.natDegree := by
  rw [rank_four_centres]
  constructor
  · intro e
    obtain ⟨p,_,hp,a⟩ := scalar_exists (m:=4) (r:=2) (by decide)
    obtain ⟨q,_,hq,b⟩ := scalar_exists (m:=4) (r:=3) (by decide)
    obtain ⟨w,_,hw,c⟩ := scalar_exists (m:=4) (r:=4) (by decide)
    exact ⟨p,q,w,hp,hq,hw,by rwa [a,b,c]⟩
  · rintro ⟨p,q,w,l,s,k,e⟩
    rwa [centre_sound l,centre_sound s,centre_sound k]

end SP03.Series
end
