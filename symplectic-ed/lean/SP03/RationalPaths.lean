module
public import SP03.PolynomialPaths
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Analysis.Real.Cardinality

/-! Restricting rational functions of the data to polynomial paths. -/
@[expose] public section
noncomputable section
namespace SP03

section
variable {σ : Type} {u : ℂ → σ → ℂ}
theorem poly_aeval (h : ∀ i, PolyFn fun t => u t i) (p : MvPolynomial σ ℚ) :
    PolyFn fun t => MvPolynomial.aeval (u t) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C]; exact .const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,MvPolynomial.aeval_X]; exact hp.mul (h i)

theorem dependent_countable [Countable σ] (h : ∀ i, PolyFn fun t => u t i)
    (a : AlgebraicIndependent ℚ (u 0)) :
    {t | ¬ AlgebraicIndependent ℚ (u t)}.Countable := by
  have : Countable (MvPolynomial σ ℚ) :=
    (AddMonoidAlgebra.coeff_injective (R:=ℚ) (M:=σ →₀ ℕ)).countable
  let E (p : {p : MvPolynomial σ ℚ // p ≠ 0}) := {t | MvPolynomial.aeval (u t) p.val = 0}
  have co (p) : (E p).Countable :=
    ((poly_aeval h p.val).finite_zero (t₀:=0)
      (fun hz => p.property (algebraicIndependent_iff.mp a p.val hz))).countable
  apply (Set.countable_iUnion co).mono
  intro t ht
  change ¬ AlgebraicIndependent ℚ (u t) at ht
  rw [algebraicIndependent_iff] at ht
  push Not at ht
  obtain ⟨p,hp,pn⟩ := ht
  exact Set.mem_iUnion.mpr ⟨⟨p,pn⟩,hp⟩

theorem independent_infinite [Countable σ] (h : ∀ i, PolyFn fun t => u t i)
    (a : AlgebraicIndependent ℚ (u 0)) :
    {t | AlgebraicIndependent ℚ (u t)}.Infinite := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  intro fin
  apply Set.not_countable_univ (α:=ℂ)
  exact (fin.countable.union (dependent_countable h a)).mono fun t _ => Classical.em _
end

variable {m : ℕ}
theorem data_eval {v : Coords m} (φ : DataField m →+* ℂ)
    (g : ∀ i, φ (dataVar m i) = v i) (p : MvPolynomial (Entry m) ℚ) :
    φ (algebraMap _ (DataField m) p) = MvPolynomial.aeval v p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C]
    exact DFunLike.congr_fun
      (RingHom.ext_rat ((φ.comp (algebraMap (MvPolynomial (Entry m) ℚ)
        (DataField m))).comp MvPolynomial.C) (algebraMap ℚ ℂ)) c
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,MvPolynomial.aeval_X,← g i]; rfl

/-- The denominator works simultaneously at every parameter admitting
a field embedding of the data field compatible with the given path. -/
def RationalOn (u : ℂ → Coords m) (f : (DataField m →+* ℂ) → ℂ → ℂ) : Prop :=
  ∃ a b : ℂ → ℂ, PolyFn a ∧ PolyFn b ∧
    ∀ t (φ : DataField m →+* ℂ), (∀ i, φ (dataVar m i) = u t i) →
      b t ≠ 0 ∧ f φ t * b t = a t

namespace RationalOn
variable {u : ℂ → Coords m} {f g : (DataField m →+* ℂ) → ℂ → ℂ}

theorem add (hf : RationalOn u f) (hg : RationalOn u g) :
    RationalOn u fun φ t => f φ t + g φ t := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  obtain ⟨c,d,hc,hd,k⟩ := hg
  refine ⟨_,_,(ha.mul hd).add (hc.mul hb),hb.mul hd,fun t φ e => ?_⟩
  obtain ⟨n,r⟩ := h t φ e
  obtain ⟨l,s⟩ := k t φ e
  exact ⟨mul_ne_zero n l,by rw [← r,← s]; ring⟩

theorem mul (hf : RationalOn u f) (hg : RationalOn u g) :
    RationalOn u fun φ t => f φ t * g φ t := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  obtain ⟨c,d,hc,hd,k⟩ := hg
  refine ⟨_,_,ha.mul hc,hb.mul hd,fun t φ e => ?_⟩
  obtain ⟨n,r⟩ := h t φ e
  obtain ⟨l,s⟩ := k t φ e
  exact ⟨mul_ne_zero n l,by rw [← r,← s]; ring⟩

theorem of_poly {z : ℂ → ℂ} (hz : PolyFn z) : RationalOn u fun _ t => z t :=
  ⟨z,fun _ => 1,hz,.const _,fun _ _ _ => ⟨one_ne_zero,mul_one _⟩⟩

theorem coeff (h : ∀ i, PolyFn fun t => u t i) (x : DataField m) :
    RationalOn u fun φ _ => φ x := by
  obtain ⟨a,b,bn,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Entry m) ℚ) x
  refine ⟨_,_,poly_aeval h a,poly_aeval h b,fun t φ e => ?_⟩
  dsimp only
  rw [← data_eval φ e,← data_eval φ e,map_div₀]
  have nz := (map_ne_zero_iff φ φ.injective).mpr
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors bn)
  exact ⟨nz,div_mul_cancel₀ _ nz⟩

theorem eval (h : ∀ i, PolyFn fun t => u t i) {z : ℂ → ℂ} (hz : PolyFn z)
    (p : Polynomial (DataField m)) :
    RationalOn u fun φ t => (p.map φ).eval (z t) := by
  induction p using Polynomial.induction_on with
  | C c => simp only [Polynomial.map_C,Polynomial.eval_C]; exact coeff h c
  | add p q hp hq => simp only [Polynomial.map_add,Polynomial.eval_add]; exact hp.add hq
  | monomial n c ih =>
    simp only [pow_succ,← mul_assoc,Polynomial.map_mul,Polynomial.eval_mul,
      Polynomial.map_X,Polynomial.eval_X] at *
    exact ih.mul (of_poly hz)

end RationalOn
end SP03
end
