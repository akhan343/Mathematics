module
public import SP03.CornerTest

/-! The monic univariate certificate is unique. A test with no
auxiliary matrix is necessary as well as sufficient in every rank. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Polynomial
variable {m r d : ℕ} {p q : Polynomial (DataField m)} {U : ComplexMat m}

section
variable [Algebra (DataField m) ℂ]
    (a : AlgebraicIndependent ℚ (flat U))
    (g : ∀ i, algebraMap (DataField m) ℂ (dataVar m i)=flat U i)
    (z : Centre U r) (h : r ≤ m)
include a g z in
theorem test_minpoly : scalarTest h (minpoly (DataField m) (value U z.val)) := by
  let K := DataField m
  let μ := minpoly K (value U z.val)
  let i : Fact (Irreducible μ) := ⟨(centre_minpoly a g z.property.1 z.property.2).1⟩
  have : CharZero (AdjoinRoot μ) := charZero_of_injective_algebraMap
    (algebraMap K (AdjoinRoot μ)).injective
  have e : μ.eval₂ (algebraMap K ℂ) (value U z.val)=0 := minpoly.aeval _ _
  let f := AdjoinRoot.lift _ _ e
  have k : f.mapMatrix (candidate μ)=z.val :=
    Matrix.ext fun s t => coordinates_lift a _ g (central_hasEnvelope z.property.1) i e (s,t)
  have u : f.mapMatrix ((AdjoinRoot.of μ).mapMatrix (genericMatrix m))=U :=
    Matrix.ext fun j l => (AdjoinRoot.lift_of e).trans (g (j,l))
  have j : (AdjoinRoot.of μ).mapMatrix (std m K)=std m (AdjoinRoot μ) := by
    rw [std_blocks,std_blocks]
    ext j l
    rcases j with j|j <;> rcases l with l|l <;> simp [Matrix.one_apply,apply_ite (AdjoinRoot.of μ)]
  change scalarTest h μ
  refine ⟨i.out.natDegree_pos,i.out.separable,?_⟩
  rw [j]
  apply ringPass_reflect f
  · rw [k,u]; exact z.property.1
  · rw [k]; exact z.property.2
  · rwa [u]
  · rw [u,k]; exact (AdjoinRoot.lift_root e).symm

include a g z in
theorem test_iff_minpoly (hp : p.Monic) :
    scalarTest h p ↔ p=minpoly (DataField m) (value U z.val) := by
  refine ⟨fun b => ?_,fun e => e.symm ▸ test_minpoly a g z h⟩
  have l := (test_roots a g b _).mpr
    ⟨z,rfl,fun y e => Subtype.ext (centre_value_injective a y.property.1 z.property.1 e)⟩
  rw [Polynomial.IsRoot.def,eval_map] at l
  have s := centre_minpoly a g z.property.1 z.property.2
  exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (integral_value a g z.property.1))
    hp (minpoly.dvd _ _ l) ((test_count b).symm.trans s.2.symm).le

end

theorem unique_test (h : r ≤ m) :
    ∃! p : Polynomial (DataField m), p.Monic ∧ scalarTest h p := by
  obtain ⟨V,a,_⟩ := witnesses m
  obtain ⟨φ,g⟩ := embed_data a
  let := φ.toAlgebra
  obtain ⟨z⟩ := centre_nonempty a h
  exact ⟨_,⟨minpoly.monic (integral_value a g z.property.1),test_minpoly a g z h⟩,
    fun _ w => (test_iff_minpoly a g z h w.1).mp w.2⟩

theorem test_of_monic_check (h : r ≤ m) (hp : p.Monic) (c : CentreCheck m r p) :
    scalarTest h p := by
  obtain ⟨V,a,_⟩ := witnesses m
  obtain ⟨φ,g⟩ := embed_data a
  let := φ.toAlgebra
  obtain ⟨z⟩ := centre_nonempty a h
  exact (test_iff_minpoly a g z h hp).mpr (scalar_unique a g z hp c)

theorem check_first (h : 1 ≤ m) :
    scalarTest h (shiftedGram (genericMatrix m)).charpoly :=
  test_of_monic_check h (charpoly_monic _) (first_scalar h).2

theorem four_first :
    let p := (shiftedGram (genericMatrix 4)).charpoly
    p.natDegree=8 ∧ Irreducible p ∧ scalarTest (show 1 ≤ 4 by decide) p :=
  ⟨(first_eliminant 4).2.trans (end_counts 4).2,(first_scalar (by decide)).1,check_first _⟩

def factor (h : r ≤ m) := (unique_test h).choose

theorem factor_spec (h : r ≤ m) :
    (factor h).Monic ∧ scalarTest h (factor h) :=
  (unique_test h).choose_spec.1

theorem factor_irreducible (h : r ≤ m) : Irreducible (factor h) := by
  obtain ⟨V,a,_⟩ := witnesses m
  obtain ⟨φ,g⟩ := embed_data a
  let := φ.toAlgebra
  obtain ⟨z⟩ := centre_nonempty a h
  rw [(test_iff_minpoly a g z h (factor_spec h).1).mp (factor_spec h).2]
  exact (centre_minpoly a g z.property.1 z.property.2).1

theorem ranks_distinct {s : ℕ} (h : r ≤ m) (k : s ≤ m) (n : r ≠ s) :
    IsCoprime (factor h) (factor k) := by
  obtain ⟨V,a,_⟩ := witnesses m
  obtain ⟨φ,g⟩ := embed_data a
  let := φ.toAlgebra
  obtain ⟨z⟩ := centre_nonempty a h
  have e := (test_roots a g (factor_spec h).2 _).mpr
    ⟨z,rfl,fun y d => Subtype.ext (centre_value_injective a y.property.1 z.property.1 d)⟩
  apply (factor_irreducible h).coprime_iff_not_dvd.mpr
  intro b
  have w : ((factor k).map (algebraMap (DataField m) ℂ)).IsRoot (value V z.val) := by
    obtain ⟨x,hx⟩ := b
    rw [Polynomial.IsRoot.def] at e
    rw [Polynomial.IsRoot.def,hx,Polynomial.map_mul,Polynomial.eval_mul,e,zero_mul]
  obtain ⟨y,l,_⟩ := (test_roots a g (factor_spec k).2 _).mp w
  have t := centre_value_injective a y.property.1 z.property.1 l
  exact n (z.property.2.symm.trans ((congrArg Matrix.rank t).symm.trans y.property.2))

theorem scalar_formula (m : ℕ) : GenericCount m
    (∑ r : Fin (m+1), 2^(m-r.val)*(factor (Nat.le_of_lt_succ r.isLt)).natDegree) := by
  apply generic_iff_degree.mpr
  rw [degree_centre]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (2^(m-i.val)*·) (test_count (factor_spec (Nat.le_of_lt_succ i.isLt)).2)

theorem four_tests (d : ℕ) : GenericCount 4 d ↔
    ∃ p q w : Polynomial (DataField 4), scalarTest (show 2 ≤ 4 by decide) p ∧
      scalarTest (show 3 ≤ 4 by decide) q ∧ scalarTest (show 4 ≤ 4 by decide) w ∧
      d=80+4*p.natDegree+2*q.natDegree+w.natDegree := by
  rw [rank_four_centres]
  constructor
  · intro e
    have b := (factor_spec (show 2 ≤ 4 by decide)).2
    have c := (factor_spec (show 3 ≤ 4 by decide)).2
    have f := (factor_spec (show 4 ≤ 4 by decide)).2
    exact ⟨_,_,_,b,c,f,by rwa [← test_count b,← test_count c,← test_count f]⟩
  · rintro ⟨p,q,w,b,c,f,e⟩
    rwa [test_count b,test_count c,test_count f]

end SP03.Series
end
