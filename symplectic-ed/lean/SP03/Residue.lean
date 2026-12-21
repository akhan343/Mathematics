module
public import SP03.Extension

/-! Residue fields of algebraic extensions of the Hahn field. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open HahnSeries IsLocalRing

variable {L : Type} [Field L] [Algebra F L] {V : ValuationSubring L}
local notation "ι" => algebraMap F L
local notation "v" => V.valuation

def constants (h : Extends V) : ℂ →+* V :=
  ((algebraMap F L).comp C).codRestrict V.toSubring fun z =>
    (V.valuation_le_one_iff _).mp ((h _).mpr (C_mem z))

omit [Algebra F L] in
theorem res_eq (x y : V) : residue V x = residue V y ↔ v ((x:L)-(y:L)) < 1 := by
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,V.valuation_lt_one_iff]
  rfl

theorem normalize (h : Extends V) {x : V} (a : IsAlgebraic F (x:L)) :
    ∃ (S : Finset ℕ) (b : ℕ → V) (c : ℕ → ℂ),
      (∃ i ∈ S, c i ≠ 0) ∧ (∑ i ∈ S, b i * x^i) = 0 ∧
      ∀ i ∈ S, residue V (b i) = residue V (constants h (c i)) := by
  classical
  let p := minpoly F (x:L)
  let S := Finset.range (p.natDegree+1)
  have nm : p.natDegree ∈ S := Finset.self_mem_range_succ _
  obtain ⟨j,hj,top⟩ := Finset.exists_max_image S (fun i => v (ι (p.coeff i))) ⟨_,nm⟩
  have pos : 0 < v (ι (p.coeff j)) := by
    have m : p.coeff p.natDegree = 1 := minpoly.monic a.isIntegral
    apply lt_of_lt_of_le _ (top _ nm)
    simp [m]
  have n : p.coeff j ≠ 0 := by
    intro e
    simp [e] at pos
  let r := fun i => p.coeff i / p.coeff j
  have ok (i) (hi : i ∈ S) : v (ι (r i)) ≤ 1 := by
    rw [show r i = p.coeff i / p.coeff j from rfl,map_div₀,map_div₀,div_le_one₀ pos]
    exact top _ hi
  let b : ℕ → V := fun i => if l : i ∈ S then
    ⟨ι (r i),(V.valuation_le_one_iff _).mp (ok _ l)⟩ else 0
  have val (i) (hi : i ∈ S) : (b i:L) = ι (r i) := by simp [b,hi]
  refine ⟨S,b,fun i => (r i).coeff 0,⟨j,hj,?_⟩,?_,?_⟩
  · simp [r,div_self n,coeff_one]
  · apply Subtype.ext
    change V.subtype _ = 0
    rw [map_sum]
    have zero : Polynomial.aeval (x:L) p = 0 := minpoly.aeval _ _
    rw [Polynomial.aeval_eq_sum_range] at zero
    calc
      _ = (∑ i ∈ S, ι (p.coeff i) * (x:L)^i) / ι (p.coeff j) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        change (b i:L) * (x:L)^i = _
        rw [val i hi,show r i = p.coeff i / p.coeff j from rfl,map_div₀,div_mul_eq_mul_div]
      _ = 0 := by
        simpa only [S,Algebra.smul_def,zero_div] using congrArg (· / ι (p.coeff j)) zero
  · intro i hi
    rw [res_eq,val i hi]
    exact approx_coeff h (ok _ hi)

theorem res_alg (h : Extends V) {x : V} (a : IsAlgebraic F (x:L)) :
    let _ := ((residue V).comp (constants h)).toAlgebra
    IsAlgebraic ℂ (residue V x) := by
  let _ := ((residue V).comp (constants h)).toAlgebra
  obtain ⟨S,b,c,⟨j,hj,n⟩,z,g⟩ := normalize h a
  refine ⟨∑ i ∈ S, Polynomial.monomial i (c i),?_,?_⟩
  · intro e
    apply n
    have eq := congrArg (fun p : Polynomial ℂ => p.coeff j) e
    simpa [Polynomial.coeff_sum,Finsupp.single_apply,hj] using eq
  · rw [map_sum,← map_zero (residue V),← z,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Polynomial.aeval_monomial,map_mul,map_pow,g _ hi]
    rfl

theorem res_surj [Algebra.IsAlgebraic F L] (h : Extends V) :
    Function.Surjective ((residue V).comp (constants h)) := by
  let _ := ((residue V).comp (constants h)).toAlgebra
  have : Algebra.IsIntegral ℂ (ResidueField V) := by
    constructor
    intro y
    obtain ⟨x,rfl⟩ := residue_surjective y
    exact (res_alg h (x:=x) (Algebra.IsAlgebraic.isAlgebraic _)).isIntegral
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=ℂ) (K:=ResidueField V)).2

end SP03.Series
end
