module
public import SP03.CentreGeneric
public import SP03.OnePoint

/-! A single central squared distance has minimal polynomial degree
equal to the entire generic count at that rank. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Polynomial
variable {m r : ℕ} {U Z : ComplexMat m} {φ : DataField m →+* ℂ}

theorem read_distance (g : ∀ i, φ (dataVar m i)=flat U i) (Z : ComplexMat m) :
    readAt φ Z (distancePoly m)=value U Z := by
  simp only [distancePoly,map_sum,map_mul,map_sub,read_const,read_var,g,flat,
    value,pairing,trace,diag_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.sub_apply,pow_two]

theorem read_univariate (g : ∀ i, φ (dataVar m i)=flat U i) (Z : ComplexMat m)
    (p : Polynomial (DataField m)) :
    readAt φ Z (Polynomial.aeval (distancePoly m) p)=(p.map φ).eval (value U Z) := by
  have k : (readAt φ Z).comp (algebraMap (DataField m) (Probe m))=φ := by
    ext c
    exact read_const _ _ _
  rw [Polynomial.aeval_def,Polynomial.hom_eval₂,k,read_distance g,Polynomial.eval_map]

theorem relation_at_one (a : AlgebraicIndependent ℚ (flat U))
    (g : ∀ i, φ (dataVar m i)=flat U i) (c : central U Z) (rZ : Z.rank=r)
    (p : Polynomial (DataField m)) :
    centreRelation (genericMatrix m) r p ↔ (p.map φ).IsRoot (value U Z) := by
  let := φ.toAlgebra
  have h : (algebraMap (DataField m) ℂ).mapMatrix (genericMatrix m)=U :=
    Matrix.ext fun i j => g (i,j)
  rw [relation_iff,h]
  constructor
  · exact fun l => l ⟨Z,c,rZ⟩
  · intro z Y
    change (p.map φ).eval (value U Y.val)=0
    rw [← read_univariate g]
    refine probe_vanishes a g c ?_ Y.property.1 (rZ.trans Y.property.2.symm) φ g
    rw [read_univariate g]
    exact z

section
variable [Algebra (DataField m) ℂ]
    (a : AlgebraicIndependent ℚ (flat U)) (g : ∀ i, algebraMap (DataField m) ℂ (dataVar m i)=flat U i)
    (c : central U Z)

include a g c in
theorem integral_value :
    IsIntegral (DataField m) (value U Z) := by
  rw [← read_distance g]
  exact (read_algebraic a g c _).isIntegral

include a g c in
theorem centre_minpoly (e : Z.rank=r) :
    Irreducible (minpoly (DataField m) (value U Z)) ∧
    (minpoly (DataField m) (value U Z)).natDegree=centreCount m r := by
  let μ := minpoly (DataField m) (value U Z)
  have i := minpoly.irreducible (integral_value a g c)
  have u : centreRelation (genericMatrix m) r μ := by
    rw [relation_at_one a g c e,Polynomial.IsRoot.def,Polynomial.eval_map]
    exact minpoly.aeval _ _
  refine ⟨i,le_antisymm ?_ ((central_minimum m r).2 ⟨μ,⟨i.ne_zero,u⟩,rfl⟩)⟩
  obtain ⟨p,⟨ne,t⟩,d⟩ := (central_minimum m r).1
  rw [relation_at_one a g c e,Polynomial.IsRoot.def,Polynomial.eval_map] at t
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ t) ne).trans d.le

include a g c in
theorem centre_degree_eq (e : Z.rank=r) (p : Polynomial (DataField m)) (i : Irreducible p)
    (z : (p.map (algebraMap (DataField m) ℂ)).IsRoot (value U Z)) :
    centreCount m r=p.natDegree := by
  have h := centre_minpoly a g c e
  rw [Polynomial.IsRoot.def,Polynomial.eval_map] at z
  have d : minpoly (DataField m) (value U Z) ∣ p := minpoly.dvd _ _ z
  rw [← h.2]
  obtain ⟨q,e⟩ := d
  have u := (i.isUnit_or_isUnit e).resolve_left h.1.not_isUnit
  rw [e,Polynomial.natDegree_mul h.1.ne_zero u.ne_zero,Polynomial.natDegree_eq_zero_of_isUnit u,add_zero]
end

end SP03.Series
end
