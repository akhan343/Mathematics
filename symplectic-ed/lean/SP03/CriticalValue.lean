module
public import SP03.FunctionField
public import Mathlib.FieldTheory.Minpoly.Finite

/-! Separation by the squared distance itself and a one-polynomial
completeness criterion over the rational function field. -/
@[expose] public section
noncomputable section
namespace SP03
open Matrix Module
variable {m : ℕ} {U X Y : ComplexMat m}

theorem value_partial (c : critical U X) (D : Derivation ℚ ℂ ℂ) (i j : Idx m)
    (h : md D U = single i j 1) :
    D (value U X) = -(2 * (X-U) i j) := by
  apply data_derivative D i j (md_tangent D c.1) h
  intro H l
  rw [← neg_sub U X,pairing,transpose_neg,neg_mul,trace_neg]
  exact neg_eq_zero.mpr (c.2 H l)

theorem value_injective (f : freeData (flat U)) (cx : critical U X) (cy : critical U Y)
    (e : value U X = value U Y) : X = Y := by
  ext i j
  obtain ⟨D,hD⟩ := f (flat (single i j 1))
  have d : md D U = single i j 1 := by ext s t; exact hD (s,t)
  have r := congrArg D e
  rw [value_partial cx D i j d,value_partial cy D i j d,neg_inj,
    mul_right_inj' (by norm_num : (2:ℂ) ≠ 0),Matrix.sub_apply,Matrix.sub_apply] at r
  simpa using r

abbrev GenericPolys (m : ℕ) := MvPolynomial (Entry m) (DataField m)
def distancePoly (m : ℕ) : GenericPolys m :=
  ∑ j : Idx m, ∑ i : Idx m,
    (MvPolynomial.X (i,j) - MvPolynomial.C (dataVar m (i,j))) ^ 2

def specializeAt (φ : DataField m →+* ℂ) (X : ComplexMat m) : GenericPolys m →+* ℂ :=
  (MvPolynomial.eval (flat X)).comp (MvPolynomial.map φ)

theorem specialize_distance (φ : DataField m →+* ℂ) (g : ∀ i, φ (dataVar m i) = flat U i)
    (X : ComplexMat m) :
    specializeAt φ X (distancePoly m) = value U X := by
  simp only [specializeAt,distancePoly,RingHom.comp_apply,map_sum,map_mul,map_sub,
    MvPolynomial.map_X,MvPolynomial.map_C,MvPolynomial.eval_X,MvPolynomial.eval_C,g,flat,
    value,pairing,trace,diag_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.sub_apply,pow_two]

theorem specialize_zero (φ : DataField m →+* ℂ) (g : ∀ i, φ (dataVar m i) = flat U i)
    (c : critical U X) (i : Entry m) : specializeAt φ X (symbolicEquations m i) = 0 := by
  have e := congrFun (specialize_form φ g) i
  change MvPolynomial.map φ (symbolicEquations m i) = fixedQuadrics (flat U) i at e
  rw [specializeAt,RingHom.comp_apply,e,eval_fixed]
  exact congrFun ((full_zero (flat U) (flat X)).mpr c) i

def valueClass (m : ℕ) : GenericRing m :=
  Ideal.Quotient.mk _ (distancePoly m)
def distanceEliminant (m : ℕ) := minpoly (DataField m) (valueClass m)

def ValueIdentity (m : ℕ) (p : Polynomial (DataField m)) :=
  ∃ a : Entry m → GenericPolys m,
    Polynomial.aeval (distancePoly m) p = ∑ i, a i * symbolicEquations m i

theorem identity_iff (p : Polynomial (DataField m)) :
    ValueIdentity m p ↔ Polynomial.aeval (valueClass m) p = 0 := by
  let I := Ideal.span (Set.range (symbolicEquations m))
  let π := Ideal.Quotient.mkₐ (DataField m) I
  have e : π (Polynomial.aeval (distancePoly m) p) = Polynomial.aeval (valueClass m) p := by
    rw [← Polynomial.aeval_algHom_apply]
    rfl
  rw [← e]
  change ValueIdentity m p ↔ Ideal.Quotient.mk I _ = 0
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_range_iff_exists_fun,ValueIdentity]
  exact exists_congr fun _ => eq_comm

theorem value_root (φ : DataField m →+* ℂ) (g : ∀ i, φ (dataVar m i) = flat U i)
    (c : critical U X) {p : Polynomial (DataField m)} (id : ValueIdentity m p) :
    (p.map φ).IsRoot (value U X) := by
  obtain ⟨a,e⟩ := id
  have q := congrArg (specializeAt φ X) e
  have k : (specializeAt φ X).comp (algebraMap (DataField m) (GenericPolys m)) = φ := by
    ext z
    change specializeAt φ X (MvPolynomial.C z) = φ z
    simp only [specializeAt,RingHom.comp_apply,MvPolynomial.map_C,MvPolynomial.eval_C]
  rw [Polynomial.aeval_def,Polynomial.hom_eval₂,k,specialize_distance φ g] at q
  simp only [map_sum,map_mul,specialize_zero φ g c,mul_zero,Finset.sum_const_zero] at q
  rwa [Polynomial.IsRoot.def,Polynomial.eval_map]

theorem value_upper {p : Polynomial (DataField m)} (ne : p ≠ 0)
    (id : ValueIdentity m p) : edDegree m ≤ p.natDegree := by
  classical
  obtain ⟨u,a,f,⟨e⟩⟩ := independent_on_open (generic_iff_open.mp (degree_spec m))
  obtain ⟨φ,g⟩ := embed_data a
  let roots := (fullEquiv u).symm.trans e
  let x (i : Fin (edDegree m)) := (roots.symm i).val
  have h (i) : critical (matrixOf u) (x i) := (roots.symm i).property
  let w := fun i => value (matrixOf u) (x i)
  have inj : Function.Injective w := fun i j he =>
    roots.symm.injective (Subtype.ext (value_injective (U:=matrixOf u) f (h i) (h j) he))
  have mem (i) : w i ∈ (p.map φ).roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (Polynomial.map_ne_zero ne)).mpr
      (value_root (U:=matrixOf u) φ g (h i) id))
  have sub : Finset.univ.image w ⊆ (p.map φ).roots.toFinset := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact mem i
  have le := ((Finset.card_le_card sub).trans (Multiset.toFinset_card_le _)).trans
    (Polynomial.card_roots' _)
  rwa [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,
    Polynomial.natDegree_map] at le

theorem eliminant_ne (m : ℕ) : distanceEliminant m ≠ 0 := by
  have := function_field_finite m
  exact minpoly.ne_zero (IsIntegral.of_finite _ _)

theorem eliminant_identity (m : ℕ) : ValueIdentity m (distanceEliminant m) :=
  (identity_iff _).mpr (minpoly.aeval _ _)

theorem eliminant_degree (m : ℕ) :
    (distanceEliminant m).natDegree = edDegree m := by
  have := function_field_finite m
  exact le_antisymm ((minpoly.natDegree_le (A:=DataField m) (valueClass m)).trans_eq
    (function_field_degree m)) (value_upper (eliminant_ne m) (eliminant_identity m))

theorem sharp_value_criterion (m d : ℕ) :
    edDegree m ≤ d ↔ ∃ p : Polynomial (DataField m), p ≠ 0 ∧ p.natDegree ≤ d ∧ ValueIdentity m p := by
  constructor
  · intro le
    exact ⟨_,eliminant_ne m,(eliminant_degree m).le.trans le,eliminant_identity m⟩
  · rintro ⟨p,ne,le,e⟩
    exact (value_upper ne e).trans le

theorem disproof_of_value {p : Polynomial (DataField 4)} (ne : p ≠ 0)
    (lt : p.natDegree < 65664) (identity : ValueIdentity 4 p) :
    ¬ (∀ m, 1 ≤ m → GenericCount m (prediction m)) := by
  intro all
  have h := value_upper ne identity
  rw [generic_iff_degree.mp (all 4 (by decide)),different.1] at h
  exact lt.not_ge h

end SP03
end
