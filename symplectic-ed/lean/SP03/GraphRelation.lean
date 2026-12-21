module
public import SP03.IncidenceChart
public import SP03.NormalSpecialization
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-! The first relation among the polynomially parametrized graph
coordinates determines the generic degree, without a radical ideal test. -/
@[expose] public section
noncomputable section
namespace SP03.Sample
open Series Polynomial
variable {m : ℕ} {U Z : ComplexMat m} {f : GraphPoly m}

abbrev separate (m : ℕ) := MvPolynomial.optionEquivLeft ℚ (Entry m)
def valueDegree (f : GraphPoly m) := (separate m f).natDegree
def overField (f : GraphPoly m) := (separate m f).map (algebraMap (DataPoly m) (DataField m))

theorem separate_eval (U Z : ComplexMat m) (f : GraphPoly m) :
    (separate m f).eval₂ (atData U) (value U Z) =
      MvPolynomial.aeval (point U Z) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [separate,atData]
  | add f g a b => rw [map_add,eval₂_add,a,b,map_add]
  | mul_X f i a =>
    rw [map_mul,eval₂_mul,a,map_mul,MvPolynomial.aeval_X]
    cases i <;> simp [separate,atData,point]

theorem field_eval {φ : DataField m →+* ℂ} (g : ∀ j, φ (dataVar m j)=flat U j)
    (f : GraphPoly m) (Z : ComplexMat m) :
    (overField f).eval₂ φ (value U Z) = MvPolynomial.aeval (point U Z) f := by
  have t : φ.comp (algebraMap (DataPoly m) (DataField m)) = atData U :=
    RingHom.ext fun x => data_eval φ g x
  rw [overField,eval₂_eq_eval_map,map_map,t,← eval₂_eq_eval_map,separate_eval]

theorem overField_ne (n : f ≠ 0) : overField f ≠ 0 := by
  intro e
  apply n
  apply (separate m).injective
  apply Polynomial.map_injective _ (IsFractionRing.injective (DataPoly m) (DataField m))
  rwa [map_zero,Polynomial.map_zero]

theorem field_deg (f : GraphPoly m) : (overField f).natDegree = valueDegree f :=
  natDegree_map_eq_of_injective (IsFractionRing.injective (DataPoly m) (DataField m)) _

theorem extend_graph (h : ∀ U Z : ComplexMat m, AlgebraicIndependent ℚ (flat U) →
    critical U Z → MvPolynomial.aeval (point U Z) f = 0) : pull m f = 0 := by
  obtain ⟨V,a,_⟩ := witnesses m
  obtain ⟨e⟩ := independent_count a
  have pos : 0 < edDegree m := by
    rw [← eliminant_degree]
    exact (eliminant_irreducible m).natDegree_pos
  let Y := e.symm ⟨0,pos⟩
  apply (pull_zero_iff _).mpr
  intro U Z c
  obtain ⟨P,Q,u,v,g₀,g₁,_,q₁,w⟩ := incidence_path (U:=V) Y.property c
  have ip : ∀ i, PolyFn fun t => flat (P t) i := fun i => u i.1 i.2
  have b : PolyFn fun t => MvPolynomial.aeval (point (P t) (Q t)) f := by
    apply poly_aeval (u:=fun t => point (P t) (Q t))
    rintro (_|i)
    · exact u.objective v
    · exact ip i
  rw [← g₁,← q₁]
  by_contra k
  exact independent_infinite ip (by rwa [g₀]) ((b.finite_zero k).subset
    (fun t ht => h _ _ ht (w t)))

theorem relation_exists (m : ℕ) : ∃ f : GraphPoly m, f ≠ 0 ∧ pull m f=0 := by
  let A := IsLocalization.integerNormalization (nonZeroDivisors (DataPoly m)) (distanceEliminant m)
  have n : A ≠ 0 := fun e =>
    eliminant_ne m (IsFractionRing.integerNormalization_eq_zero_iff.mp e)
  refine ⟨(separate m).symm A,?_,extend_graph ?_⟩
  · rw [ne_eq,EmbeddingLike.map_eq_zero_iff]
    exact n
  · intro U Z a c
    obtain ⟨φ,g⟩ := embed_data a
    have k := value_root φ g c (eliminant_identity m)
    rw [Polynomial.IsRoot.def,eval_map] at k
    have t : φ.comp (algebraMap (DataPoly m) (DataField m)) = atData U :=
      RingHom.ext fun x => data_eval φ g x
    rw [← separate_eval,AlgEquiv.apply_symm_apply,← t]
    exact IsLocalization.integerNormalization_eval₂_eq_zero _ φ _ k

theorem graph_upper (n : f ≠ 0) (h : pull m f=0) : edDegree m ≤ valueDegree f := by
  obtain ⟨U,a,_⟩ := witnesses m
  obtain ⟨φ,g⟩ := embed_data a
  by_contra! k
  rw [← field_deg] at k
  obtain ⟨X,c,v⟩ := misses_value a φ (overField_ne n) k
  exact v (by rw [eval_map,matrix_flat,field_eval g]; exact (pull_zero_iff _).mp h _ _ c)

def IsFirst (f : GraphPoly m) :=
  f ≠ 0 ∧ pull m f=0 ∧ ∀ g : GraphPoly m, g ≠ 0 → pull m g=0 → f.totalDegree ≤ g.totalDegree

theorem first_exists (m : ℕ) : ∃ f : GraphPoly m, IsFirst f := by
  classical
  have t : ∃ d, ∃ f : GraphPoly m, f ≠ 0 ∧ pull m f=0 ∧ f.totalDegree=d := by
    obtain ⟨f,n,h⟩ := relation_exists m
    exact ⟨_,f,n,h,rfl⟩
  obtain ⟨f,n,h,e⟩ := Nat.find_spec t
  exact ⟨f,n,h,fun g a b => e.le.trans (Nat.find_min' t ⟨g,a,b,rfl⟩)⟩

theorem first_irreducible (h : IsFirst f) : Irreducible f := by
  have u (p : GraphPoly m) (n : p ≠ 0) (d : p.totalDegree=0) : IsUnit p := by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at d
    have v : p.coeff 0 ≠ 0 := fun e => n (d.trans (by rw [e,map_zero]))
    exact d.symm ▸ (isUnit_iff_ne_zero.mpr v).map MvPolynomial.C
  refine ⟨fun unit => ?_,fun a b e => ?_⟩
  · exact (unit.map (pull m)).ne_zero h.2.1
  · have ne := h.1
    have k := h.2.1
    rw [e] at ne
    rw [e,map_mul] at k
    obtain ⟨na,nb⟩ := mul_ne_zero_iff.mp ne
    have d := congrArg MvPolynomial.totalDegree e
    rw [MvPolynomial.totalDegree_mul_of_isDomain na nb] at d
    rcases mul_eq_zero.mp k with z|z
    · have l := h.2.2 _ na z
      exact .inr (u b nb (by omega))
    · have l := h.2.2 _ nb z
      exact .inl (u a na (by omega))

theorem first_overField (h : IsFirst f) : Irreducible (overField f) := by
  have i := (first_irreducible h).map (separate m)
  have p : 0 < valueDegree f :=
    ((eliminant_irreducible m).natDegree_pos.trans_eq (eliminant_degree m)).trans_le
      (graph_upper h.1 h.2.1)
  exact ((i.isPrimitive p.ne').irreducible_iff_irreducible_map_fraction_map
    (K:=DataField m)).mp i

theorem irreducible_degree {K : Type} [Field K] [Algebra K ℂ]
    {p : Polynomial K} (i : Irreducible p) {x : ℂ} (e : Polynomial.aeval x p=0) :
    (minpoly K x).natDegree=p.natDegree := by
  have t : IsAlgebraic K x := ⟨p,i.ne_zero,e⟩
  have v := minpoly.irreducible t.isIntegral
  obtain ⟨q,f⟩ := minpoly.dvd K x e
  have u := (i.isUnit_or_isUnit f).resolve_left v.not_isUnit
  rw [f,natDegree_mul v.ne_zero u.ne_zero,natDegree_eq_zero_of_isUnit u,add_zero]

theorem first_exact (h : IsFirst f) : GenericCount m (valueDegree f) := by
  obtain ⟨U,a,_⟩ := witnesses m
  obtain ⟨φ,g⟩ := embed_data a
  let := φ.toAlgebra
  have p : 0 < edDegree m :=
    (eliminant_irreducible m).natDegree_pos.trans_eq (eliminant_degree m)
  obtain ⟨e⟩ := independent_count a
  let Z := e.symm ⟨0,p⟩
  have k := value_root φ g Z.property (eliminant_identity m)
  rw [Polynomial.IsRoot.def,eval_map] at k
  have v := (field_eval g f Z.val).trans ((pull_zero_iff f).mp h.2.1 U _ Z.property)
  apply generic_iff_degree.mpr
  rw [← eliminant_degree,← field_deg]
  exact (irreducible_degree (eliminant_irreducible m) (x:=value U Z.val) k).symm.trans
    (irreducible_degree (first_overField h) v)

end SP03.Sample
end
