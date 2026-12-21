module
public import SP03.SteinBasis

/-! Quadratic constants in polynomial tests on the generic critical incidence. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

variable {R : Type} [CommRing R] {U X : ComplexMat m}

theorem quadratic_normal (p : Polynomial R) :
    ∃ a b : R, ∀ (f : R →+* ℂ) (z : ℂ), z*z= -1 →
      Polynomial.eval₂RingHom f z p = f a + z*f b := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨a,0,fun f z _ => by simp⟩
  | add p q u v =>
    obtain ⟨a,b,h⟩ := u
    obtain ⟨c,d,k⟩ := v
    refine ⟨a+c,b+d,fun f z e => ?_⟩
    rw [map_add,h f z e,k f z e,map_add,map_add,mul_add]
    ring
  | monomial n r h =>
    obtain ⟨a,b,k⟩ := h
    refine ⟨-b,a,fun f z e => ?_⟩
    rw [pow_succ,← mul_assoc,map_mul,k f z e,map_neg]
    have w : Polynomial.eval₂RingHom f z Polynomial.X=z := by simp
    rw [w,add_mul,mul_right_comm z _ z,e,neg_one_mul,mul_comm (f a),add_comm]

theorem transfer (s : IsField R) (p : Polynomial R) (f g : R →+* ℂ)
    (k : Polynomial.eval₂RingHom f Complex.I p=0) :
    Polynomial.eval₂RingHom g Complex.I p * Polynomial.eval₂RingHom g (-Complex.I) p=0 := by
  obtain ⟨a,b,h⟩ := quadratic_normal p
  have n (q : R →+* ℂ) :
      Polynomial.eval₂RingHom q Complex.I p * Polynomial.eval₂RingHom q (-Complex.I) p =
      q (a*a+b*b) := by
    rw [h q _ Complex.I_mul_I,h q _ (by rw [neg_mul_neg,Complex.I_mul_I]),
      neg_mul,← sub_eq_add_neg,← sq_sub_sq, mul_pow,Complex.I_sq,neg_one_mul,
      sub_neg_eq_add,map_add,map_mul,map_mul,sq,sq]
  have e := (n f).symm
  rw [k,zero_mul] at e
  let := s.toField
  rw [n,f.injective (e.trans (map_zero f).symm),map_zero]

def datum (m : ℕ) : Mat m (GenericRing m) :=
  of fun i j => Ideal.Quotient.mk _ (MvPolynomial.C (dataVar m (i,j)))
def point (m : ℕ) : Mat m (GenericRing m) :=
  of fun i j => Ideal.Quotient.mk _ (MvPolynomial.X (i,j))

theorem embed_incidence (a : AlgebraicIndependent ℚ (flat U)) (c : critical U X) :
    ∃ f : GenericRing m →+* ℂ, (datum m).map f=U ∧ (point m).map f=X := by
  obtain ⟨φ,g⟩ := embed_data a
  let I := Ideal.span (Set.range (symbolicEquations m))
  have le : I ≤ RingHom.ker (specializeAt φ X) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact specialize_zero φ g c i
  refine ⟨Ideal.Quotient.lift I (specializeAt φ X) (fun _ e => le e),?_,?_⟩
  · ext i j
    change specializeAt φ X (MvPolynomial.C (dataVar m (i,j)))=U i j
    simp only [specializeAt,RingHom.comp_apply,MvPolynomial.map_C,MvPolynomial.eval_C,g]
    rfl
  · ext i j
    change specializeAt φ X (MvPolynomial.X (i,j))=X i j
    simp only [specializeAt,RingHom.comp_apply,MvPolynomial.map_X,MvPolynomial.eval_X]
    rfl

theorem universal_test (test : ∀ {K : Type} [CommRing K], K → Mat m K → Mat m K → K)
    (natural : ∀ {K L : Type} [CommRing K] [CommRing L] (f : K →+* L)
      (z : K) (V Y : Mat m K), f (test z V Y)=test (f z) (V.map f) (Y.map f))
    (V Y : Mat m R) :
    ∃ p : Polynomial R, ∀ (f : R →+* ℂ) (z : ℂ),
      Polynomial.eval₂RingHom f z p = test z (V.map f) (Y.map f) := by
  refine ⟨test Polynomial.X (V.map Polynomial.C) (Y.map Polynomial.C),fun f z => ?_⟩
  have t (A : Mat m R) :
      (A.map Polynomial.C).map (Polynomial.eval₂RingHom f z)=A.map f := by
    ext; simp
  rw [natural,t,t,show Polynomial.eval₂RingHom f z Polynomial.X=z by simp]

/-- A polynomial test with Gaussian coefficients passes at all independent data
if it passes with both embeddings of ℚ(i) at one incidence point. -/
theorem open_test (test : ∀ {K : Type} [CommRing K], K → Mat m K → Mat m K → K)
    (natural : ∀ {K L : Type} [CommRing K] [CommRing L] (f : K →+* L)
      (z : K) (V Y : Mat m K), f (test z V Y)=test (f z) (V.map f) (Y.map f))
    (a : AlgebraicIndependent ℚ (flat U)) (c : critical U X)
    {V Y : ComplexMat m} (l : critical V Y)
    (e : test Complex.I V Y * test (-Complex.I) V Y ≠ 0) :
    test Complex.I U X ≠ 0 := by
  obtain ⟨p,eval⟩ := universal_test (@test) (@natural) (datum m) (point m)
  obtain ⟨f,d,x⟩ := embed_incidence a c
  intro bad
  have q : Polynomial.eval₂RingHom f Complex.I p=0 := by rw [eval,d,x,bad]
  obtain ⟨P,Q,u,v,u₀,u₁,_,v₁,k⟩ := incidence_path c l
  have pol (z : ℂ) : PolyFn (fun t => test z (P t) (Q t)) := by
    choose M s using u
    choose N r using v
    refine ⟨test (Polynomial.C z) (of M) (of N),fun t => ?_⟩
    have b : (of M).map (Polynomial.evalRingHom t)=P t := Matrix.ext fun i j => s i j t
    have w : (of N).map (Polynomial.evalRingHom t)=Q t := Matrix.ext fun i j => r i j t
    exact (natural (Polynomial.evalRingHom t) _ (of M) (of N)).trans
      (by rw [b,w,show Polynomial.evalRingHom t (Polynomial.C z)=z by simp])
  have good : test Complex.I (P 1) (Q 1) * test (-Complex.I) (P 1) (Q 1) ≠ 0 := by
    rwa [u₁,v₁]
  have ip : ∀ i, PolyFn fun t => flat (P t) i := fun i => u i.1 i.2
  obtain ⟨t,atP,ok⟩ := (independent_infinite ip (by rwa [u₀])).exists_notMem_finite
    (((pol Complex.I).mul (pol (-Complex.I))).finite_zero good)
  obtain ⟨g,h,y⟩ := embed_incidence atP (k t)
  have w := transfer (generic_isField m) p f g q
  rw [eval,eval,h,y] at w
  exact ok w

end SP03.Stein
