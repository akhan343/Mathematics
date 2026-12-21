module
public import SP03.GraphGrid

/-! The primitive relation divides every passing polynomial before
specialization. One degree-preserving irreducible specialization and
a graph identity suffice for exactness. -/
@[expose] public section
noncomputable section
namespace SP03.Sample
open Series Polynomial
variable {m : ℕ} {f g : GraphPoly m}

theorem first_divides (h : IsFirst f) (z : pull m g=0) : separate m f ∣ separate m g := by
  have i := (first_irreducible h).map (separate m)
  have b : 0 < valueDegree f :=
    ((eliminant_irreducible m).natDegree_pos.trans_eq (eliminant_degree m)).trans_le
      (graph_upper h.1 h.2.1)
  apply (i.isPrimitive b.ne').dvd_of_fraction_map_dvd_fraction_map (K:=DataField m)
  change overField f ∣ overField g
  obtain ⟨U,a,_⟩ := witnesses m
  obtain ⟨φ,e⟩ := embed_data a
  let := φ.toAlgebra
  obtain ⟨r⟩ := independent_count a
  let Z := r.symm ⟨0,by rw [generic_iff_degree.mp (first_exact h)]; exact b⟩
  have vanish (u : GraphPoly m) (v : pull m u=0) :
      Polynomial.aeval (value U Z.val) (overField u) = 0 :=
    (field_eval e u Z.val).trans ((pull_zero_iff u).mp v U _ Z.property)
  have root := vanish f h.2.1
  have s : IsAlgebraic (DataField m) (value U Z.val) := ⟨_,overField_ne h.1,root⟩
  obtain ⟨y,l⟩ := minpoly.dvd _ _ root
  have w := ((first_overField h).isUnit_or_isUnit l).resolve_left
    (minpoly.irreducible s.isIntegral).not_isUnit
  rw [l]
  obtain ⟨q,bq⟩ := minpoly.dvd _ _ (vanish g z)
  obtain ⟨v,u⟩ := isUnit_iff_exists_inv.mp w
  exact ⟨v*q,by rw [mul_assoc,← mul_assoc y,u,one_mul,bq]⟩

theorem graph_principal (h : IsFirst f) : pull m g=0 ↔ f ∣ g := by
  constructor
  · intro e
    obtain ⟨p,l⟩ := first_divides h e
    exact ⟨(separate m).symm p, by
      apply (separate m).injective
      rw [map_mul,AlgEquiv.apply_symm_apply,l]⟩
  · rintro ⟨q,rfl⟩
    rw [map_mul,h.2.1,zero_mul]

theorem specialized_exact {K : Type} [Field K] (φ : DataPoly m →+* K)
    (z : pull m g=0) (i : Irreducible ((separate m g).map φ))
    (d : ((separate m g).map φ).natDegree = valueDegree g) :
    GenericCount m (valueDegree g) := by
  obtain ⟨f,h⟩ := first_exists m
  obtain ⟨q,e⟩ := first_divides h z
  have p := generic_iff_degree.mp (first_exact h)
  have a : 0 < (separate m f).natDegree := by
    change 0 < valueDegree f
    rw [← p,← eliminant_degree]
    exact (eliminant_irreducible m).natDegree_pos
  have n := i.ne_zero
  rw [e,Polynomial.map_mul] at n
  obtain ⟨x,y⟩ := mul_ne_zero_iff.mp n
  have nf : separate m f ≠ 0 := fun t => x (by rw [t,Polynomial.map_zero])
  have nq : q ≠ 0 := fun t => y (by rw [t,Polynomial.map_zero])
  have l : (separate m g).map φ = (separate m f).map φ * q.map φ :=
    by rw [e,Polynomial.map_mul]
  unfold valueDegree at d
  rw [l,natDegree_mul x y,e,natDegree_mul nf nq] at d
  have u := natDegree_map_le (f:=φ) (p:=q)
  have v := natDegree_map_le (f:=φ) (p:=separate m f)
  rcases i.isUnit_or_isUnit l with t|t
  · have := natDegree_eq_zero_of_isUnit t
    omega
  · have := natDegree_eq_zero_of_isUnit t
    apply generic_iff_degree.mpr
    rw [p,valueDegree,valueDegree,e,natDegree_mul nf nq]
    omega

/-- For the lower test a finite list of rows can replace all points of the
grid. The upper test is a polynomial identity. -/
theorem subset_exact {ι : Type} (points : ι → Params m → ℚ)
    (n : f ≠ 0) (z : pull m f=0) (l : ∀ g : GraphPoly m, g.totalDegree < f.totalDegree →
      (∀ i, MvPolynomial.eval (fun a => MvPolynomial.eval (points i) (chart m a)) g=0) → g=0) :
    GenericCount m (valueDegree f) := by
  refine first_exact ⟨n,z,fun g ng h => le_of_not_gt fun k => ng (l g k (fun i => ?_))⟩
  rw [← MvPolynomial.aeval_eq_eval]
  simp only [← MvPolynomial.aeval_eq_eval,← MvPolynomial.comp_aeval_apply]
  exact (congrArg (MvPolynomial.aeval (points i)) h).trans (map_zero _)

end SP03.Sample
end
