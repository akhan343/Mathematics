module
public import SP03.ConeProductDescent
public import SP03.CentralUniversal
public import SP03.ConeCutoff

/-! Clear a common rational denominator for the coefficients of an auxiliary
polynomial. Specialize its variables only afterward, so the denominator
does not depend on the auxiliary variables. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation.CutProduct
open MvPolynomial
set_option maxHeartbeats 1600000
variable {m : ℕ} {σ : Type}

theorem denominators (u : Coords m) (φ : DataField m →+* ℂ)
    (g : ∀ i, φ (dataVar m i) = u i) (s : Finset σ) (x : σ → ℂ)
    (h : ∀ i, x i ∈ Set.range φ) :
    ∃ (A : σ → DataPoly m) (D : DataPoly m), aeval u D ≠ 0 ∧
      ∀ i ∈ s, aeval u (A i) = x i * aeval u D := by
  classical
  choose r k using h
  choose a b t using fun i => fraction_data (r i)
  let D := ∏ i ∈ s, b i
  let A (i : σ) := a i * ∏ j ∈ s.erase i, b j
  refine ⟨A,D,?_,fun i hi => ?_⟩
  · unfold D
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (t i _ φ g).1
  simp only [A,D,map_mul,map_prod]
  rw [← (t i _ φ g).2, k i, mul_assoc,
    Finset.mul_prod_erase _ (fun j => aeval u (b j)) hi]

theorem transport_rat (f : ℂ →+* F) (u : Coords m) (p : DataPoly m) :
    eval (fun i => f (u i)) (MvPolynomial.map (algebraMap ℚ F) p) = f (aeval u p) := by
  rw [MvPolynomial.eval_map,map_aeval]
  rw [show f.comp (algebraMap ℚ ℂ) = algebraMap ℚ F from
    RingHom.ext fun z => f.map_rat_algebraMap z]
  rfl

theorem fixed_power (δ : Derivation ℚ F F) (w : σ → F) (h : ∀ j, δ (w j) = 0)
    (d : σ →₀ ℕ) : δ (d.prod fun j n => w j ^ n) = 0 := by
  rw [Finsupp.prod]
  apply Finset.prod_induction _ (fun x => δ x = 0)
  · intro a b ha hb
    rw [Derivation.leibniz,ha,hb,smul_zero,smul_zero,add_zero]
  · exact δ.map_one_eq_zero
  intro i _
  rw [Derivation.leibniz_pow,h,smul_zero,smul_zero]

theorem clear (u : Coords m) (p : MvPolynomial σ ℂ)
    (φ : DataField m →+* ℂ) (g : ∀ i, φ (dataVar m i) = u i)
    (h : ∀ i, p.coeff i ∈ Set.range φ)
    (δ : Derivation ℚ F F) (w : σ → F) (k : ∀ j, δ (w j) = 0) :
    ∃ P Q : MvPolynomial (Entry m) F, (∀ i, δ (P.coeff i) = 0) ∧
      (∀ i, δ (Q.coeff i) = 0) ∧
      ∀ f : ℂ →+* F,
        eval (fun i => f (u i)) Q ≠ 0 ∧
        eval (fun i => f (u i)) P = eval (fun i => f (u i)) Q *
          eval w (MvPolynomial.map f p) := by
  classical
  obtain ⟨A,D,ne,t⟩ := denominators u φ g p.support (fun i => p.coeff i) h
  let P := ∑ i ∈ p.support, C (i.prod fun j n => w j ^ n) *
    MvPolynomial.map (algebraMap ℚ F) (A i)
  let Q := MvPolynomial.map (algebraMap ℚ F) D
  refine ⟨P,Q,fun l => ?_,fun l => ?_,fun f => ?_⟩
  · unfold P
    rw [coeff_sum,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_C_mul,MvPolynomial.coeff_map,Derivation.leibniz,δ.map_algebraMap,
      fixed_power δ w k,smul_zero,smul_zero,add_zero]
  · unfold Q
    rw [MvPolynomial.coeff_map,δ.map_algebraMap]
  unfold Q P
  rw [transport_rat, map_sum]
  refine ⟨(map_ne_zero_iff f f.injective).mpr ne,?_⟩
  conv => rhs; rhs; rw [p.as_sum]
  rw [map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_mul,eval_C,transport_rat,t _ hi,map_mul,map_monomial,eval_monomial]
  ring

#print axioms clear
end SP03.Series.PoleVariation.CutProduct
end
