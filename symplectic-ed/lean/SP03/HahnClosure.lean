module
public import SP03.Residue

/-! Completeness of the rational-exponent series field over the complex
numbers for algebraic root counting. We construct a best approximation
in an overfield, then improve any nonzero error by one leading term. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open HahnSeries IsLocalRing

variable {L : Type} [Field L] [Algebra F L] {V : ValuationSubring L}
local notation "ι" => algebraMap F L
local notation "v" => V.valuation

def close (V : ValuationSubring L) (x : L) (q : ℚ) (b : F) :=
  V.valuation (x - ι b) < V.valuation (ι (term q))

variable (h : Extends V)
include h

theorem compatible {x : L} {a b : F} {i q : ℚ} (e : close V x q a) (k : close V x i b)
    (l : i ≤ q) : a.coeff i = b.coeff i := by
  have le : v (ι (term q)) ≤ v (ι (term i)) := by
    rwa [cmp h (term_ne _) (term_ne _),term_order,term_order]
  have p : v (ι (a-b)) < v (ι (term i)) := by
    rw [map_sub,show ι a - ι b = (x - ι b) - (x - ι a) by abel]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt k (lt_of_lt_of_le e le))
  exact sub_eq_zero.mp ((lower h).mp p i le_rfl)

/-- The truncations forced by all approximants form a single Hahn series. -/
theorem best (x : L) :
    ∃ y : F, ∀ q a, close V x q a → close V x q y := by
  classical
  let f := fun i => if e : ∃ a, close V x i a then e.choose.coeff i else (0:ℂ)
  have agree (q : ℚ) (a : F) (e : close V x q a) (i : ℚ) (l : i ≤ q) :
      f i = a.coeff i := by
    have z : ∃ b, close V x i b := by
      refine ⟨a, lt_of_lt_of_le e ?_⟩
      rwa [cmp h (term_ne _) (term_ne _),term_order,term_order]
    rw [show f i = _ from dite_eq_left z]
    exact (compatible h e z.choose_spec l).symm
  have wf : (Function.support f).IsPWO := by
    rw [Set.isPWO_iff_isWF,Set.isWF_iff_no_descending_seq]
    intro g down sub
    have nz : f (g 0) ≠ 0 := sub 0
    have e : ∃ a, close V x (g 0) a := by
      by_contra bad
      exact nz (dite_eq_right bad)
    obtain ⟨a,l⟩ := e
    apply Set.isWF_iff_no_descending_seq.mp a.isWF_support g down
    intro n
    rw [mem_support,← agree _ _ l _ (down.antitone (Nat.zero_le n))]
    exact sub n
  let y : F := ⟨f,wf⟩
  refine ⟨y,fun q a e => ?_⟩
  have b : v (ι (y-a)) < v (ι (term q)) := by
    apply (lower h).mpr
    intro i l
    rw [coeff_sub]
    exact sub_eq_zero.mpr (agree q a e i l)
  rw [map_sub] at b
  change v (x-ι y) < _
  rw [← sub_sub_sub_cancel_right x (ι y) (ι a)]
  exact (Valuation.map_sub _ _ _).trans_lt (max_lt e b)

variable [Algebra.IsAlgebraic F L]

theorem improve {x : L} {y : F} {q : ℚ} (e : v (x-ι y) = v (ι (term q))) :
    ∃ a, close V x q a := by
  let t := ι (term q)
  have pos : 0 < v t := by simp [pos_iff_ne_zero,t,term_ne]
  have k : (x-ι y)/t ∈ V := by
    rw [← V.valuation_le_one_iff,map_div₀,div_le_one₀ pos]
    exact e.le
  let w : V := ⟨_,k⟩
  obtain ⟨c,hc⟩ := res_surj h (residue V w)
  have r : v ((x-ι y)/t - ι (C c)) < 1 :=
    (res_eq w (constants h c)).mp hc.symm
  rw [div_sub' (show t ≠ 0 by simp [t,term_ne]),map_div₀,div_lt_one₀ pos] at r
  refine ⟨y + term q * C c,?_⟩
  unfold close
  rw [map_add,map_mul,← sub_sub]
  exact r

theorem onto : Function.Surjective (algebraMap F L) := by
  intro x
  obtain ⟨y,b⟩ := best h x
  refine ⟨y,?_⟩
  by_contra ne
  obtain ⟨q,e⟩ := value_level h (Algebra.IsAlgebraic.isAlgebraic (x-ι y))
    (sub_ne_zero.mpr (Ne.symm ne))
  obtain ⟨a,r⟩ := improve h e
  exact e.not_lt (b _ a r)
omit h in
theorem algebraically_closed : IsAlgClosed F := by
  apply IsAlgClosed.of_finiteDimensional_imp_finrank_eq_one
  intro K _ _ _
  obtain ⟨W,w⟩ := extend K
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    ⟨(algebraMap F K).injective,onto w⟩

open Cardinal
omit h in
theorem complex_model : Nonempty (F ≃+* ℂ) := by
  have := algebraically_closed
  have e : #F = #ℂ := by
    apply le_antisymm
    · have le : #F ≤ #(ℚ → ℂ) := mk_le_of_injective
        (show Function.Injective (fun x : F => x.coeff) from
          fun _ _ k => HahnSeries.ext k)
      apply le.trans
      rw [mk_arrow,mk_eq_aleph0 ℚ,mk_complex,lift_id,lift_id,continuum_power_aleph0]
    · exact mk_le_of_injective (C : ℂ →+* F).injective
  apply IsAlgClosed.ringEquiv_of_equiv_of_charZero _ (Cardinal.eq.mp e)
  rw [e,mk_complex]
  exact aleph0_lt_continuum

end SP03.Series
end
