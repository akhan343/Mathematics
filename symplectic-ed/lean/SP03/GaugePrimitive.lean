module
public import SP03.GaugeQuotient
public import SP03.CentrePrimitive

/-! A quadratic primitive element in the compressed algebra. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge
open Matrix
variable {m r : ℕ}

open Module MvPolynomial
variable {U : ComplexMat m} {p : Args r} {E A B : Thin m r}

theorem Fit.score (x : Fit E U p A B) :
    value U (A*Bᵀ) = (Uᵀ*U).trace - (sym p.2*sym p.1).trace := by
  have t : Aᵀ*(U-A*Bᵀ)*B=0 := by
    rw [Matrix.mul_assoc,x.normal.1,← Matrix.mul_assoc,← Matrix.mul_assoc,x.isoA,
      Matrix.zero_mul]
  have w : Aᵀ*U*B=sym p.2*sym p.1 := by
    rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc Aᵀ A,Matrix.mul_assoc _ Bᵀ,
      x.gramA,x.gramB,sub_eq_zero] at t
    exact t
  have b : ((A*Bᵀ)ᵀ*U).trace=(sym p.2*sym p.1).trace := by
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,trace_mul_comm,w]
  have d : (Uᵀ*(A*Bᵀ)).trace=(sym p.2*sym p.1).trace := by
    rw [← trace_transpose,transpose_mul,transpose_transpose,b]
  have c : ((A*Bᵀ)ᵀ*(A*Bᵀ)).trace=(sym p.2*sym p.1).trace := by
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc Aᵀ,
      Matrix.mul_assoc _ Bᵀ,x.gramA,x.gramB]
  rw [value,pairing,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,
    trace_sub,trace_sub,b,c,d]
  ring

def scorePoly (m r : ℕ) : MvPolynomial (Slot r) (DataField m) :=
  let v : Slot r → MvPolynomial (Slot r) (DataField m) := X
  let part (b : Bool) := (C (2:DataField m)⁻¹ : MvPolynomial (Slot r) (DataField m)) •
    (read v b + (read v b)ᵀ)
  C ((inputs m)ᵀ*inputs m).trace - (part false*part true).trace

def score (h : r ≤ m) : AlgebraOf h :=
  Ideal.Quotient.mk _ (scorePoly m r)
def eliminant (h : r ≤ m) := minpoly (DataField m) (score h)

section
variable [Algebra (DataField m) ℂ] (g : ∀ i, algebraMap (DataField m) ℂ (dataVar m i)=flat U i)

include g in
theorem evaluate_score (w : Slot r → ℂ) :
    aeval w (scorePoly m r) = (Uᵀ*U).trace - (sym (arg w).2*sym (arg w).1).trace := by
  have k : algebraMap (DataField m) ℂ (2:DataField m)=2 := map_ofNat _ 2
  simp only [scorePoly,trace,diag_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,
    Matrix.add_apply,smul_eq_mul,inputs,Matrix.of_apply,map_sub,map_sum,map_mul,map_add,aeval_C,
    aeval_X,g,flat,sym,arg,read,map_inv₀,k]

include g in
theorem evaluate_rows (h : r ≤ m) (w : Zeros (incl h ℂ) U) :
    ∃ f : AlgebraOf h →ₐ[DataField m] ℂ, ∃ Z : Centre U r, f (score h) = value U Z.val := by
  let I := Ideal.span (Set.range (genericRows h))
  let q : MvPolynomial (Slot r) (DataField m) →ₐ[DataField m] ℂ := aeval w.val
  have l : I ≤ RingHom.ker q := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change aeval w.val (genericRows h i)=0
    rw [MvPolynomial.aeval_def,← eval_map,congrFun (specialize h _ g) i]
    exact congrFun w.property i
  let f : AlgebraOf h →ₐ[DataField m] ℂ := Ideal.Quotient.liftₐ I q (fun _ b => l b)
  have x := exact_locus.mp (zeros_locus w.property)
  exact ⟨f,⟨_,x.central,x.chart.rank⟩,(evaluate_score g w.val).trans x.score.symm⟩
end

theorem primitive (h : r ≤ m) :
    Irreducible (eliminant h) ∧ (eliminant h).natDegree=centreCount m r := by
  obtain ⟨V,a,_⟩ := witnesses m
  obtain ⟨φ,b⟩ := embed_data a
  let := φ.toAlgebra
  have g : ∀ i, algebraMap (DataField m) ℂ (dataVar m i)=flat V i := b
  obtain ⟨e⟩ := exact_count h a
  let w := (rootEquiv h V).symm (e.symm ⟨0,centre_positive h⟩)
  obtain ⟨f,Z,t⟩ := evaluate_rows g h w
  have := finite_algebra h
  have c := centre_minpoly a g Z.property.1 Z.property.2
  have l : minpoly (DataField m) (value V Z.val) ∣ eliminant h := by
    apply minpoly.dvd
    rw [← t,Polynomial.aeval_algHom_apply,eliminant,minpoly.aeval,map_zero]
  have u : (eliminant h).natDegree ≤ centreCount m r :=
    (minpoly.natDegree_le _).trans (dimension_eq h).le
  have eq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (integral_value a g Z.property.1)) (minpoly.monic (IsIntegral.of_finite _ _))
    l (u.trans c.2.ge)
  change eliminant h = _ at eq
  rwa [eq]

theorem presentation (h : r ≤ m) :
    ∃ e : AlgebraOf h ≃ₐ[DataField m] AdjoinRoot (eliminant h),
      e (score h) = AdjoinRoot.root (eliminant h) := by
  have := finite_algebra h
  exact present_of_degree (score h) ((primitive h).2.trans (dimension_eq h).symm)

theorem field (h : r ≤ m) : IsField (AlgebraOf h) := by
  have : Fact (Irreducible (eliminant h)) := ⟨(primitive h).1⟩
  obtain ⟨e,_⟩ := presentation h
  exact MulEquiv.isField (Field.toIsField _) e.toRingEquiv.toMulEquiv

end SP03.Series.Gauge
end
