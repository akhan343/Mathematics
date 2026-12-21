module
public import SP03.FlowRayReplace
public import SP03.PolynomialPaths

/-! A line meeting the free locus is free outside countably many parameters.
This applies the polynomial path argument of RationalPaths over the larger
coefficient field of the diagonal normal forms. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix
variable {d : Idx 4 → ℂ} {V : ComplexMat 4}

theorem poly_shift (V E : ComplexMat 4) (p : MvPolynomial (Entry 4) (constants d)) :
    PolyFn fun t => MvPolynomial.aeval (flat (V+t • E)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C]; exact .const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.aeval_X]
    exact hp.mul ((PolyFn.const (flat V i)).add (PolyFn.var.mul (.const (flat E i))))

theorem shift_exceptional (h : FreeRay d V) (E : ComplexMat 4) :
    {t : ℂ | ¬ FreeRay d (V+t • E)}.Countable := by
  have : Countable (enlarge d V) := enlarge_countable d V
  have : Countable (constants d) :=
    (IntermediateField.inclusion (constants_le_enlarge d V)).injective.countable
  have : Countable (MvPolynomial (Entry 4) (constants d)) :=
    (AddMonoidAlgebra.coeff_injective (R:=constants d) (M:=Entry 4 →₀ ℕ)).countable
  let bad (p : {p : MvPolynomial (Entry 4) (constants d) // p ≠ 0}) :=
    {t : ℂ | MvPolynomial.aeval (flat (V+t • E)) p.val = 0}
  have co (p) : (bad p).Countable := by
    apply Set.Finite.countable
    apply (poly_shift V E p.val).finite_zero (t₀:=0)
    simp only [zero_smul,add_zero]
    exact fun z => p.property (algebraicIndependent_iff.mp h _ z)
  apply (Set.countable_iUnion co).mono
  intro t ht
  change ¬ AlgebraicIndependent (constants d) (flat (V+t • E)) at ht
  rw [algebraicIndependent_iff] at ht
  push Not at ht
  obtain ⟨p,hp,pn⟩ := ht
  exact Set.mem_iUnion.mpr ⟨⟨p,pn⟩,hp⟩

theorem free_shift (h : FreeRay d V) (E : ComplexMat 4) :
    ∃ t : ℂ, t ≠ 0 ∧ FreeRay d (V+t • E) := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  by_contra! hn
  apply Set.not_countable_univ (α:=ℂ)
  apply ((shift_exceptional h E).insert 0).mono
  intro t _
  by_cases z : t=0
  · simp [z]
  exact Set.mem_insert_of_mem _ (hn t z)

end SP03.Series.DiagPhase.FlowPole
end
