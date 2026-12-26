module
public import SP03.SymPlaceGeneric
public import SP03.SymCompressField

/-! Spreading a finite spanning list and its multiplication table from the
ten-parameter fraction field to a principal open of the integer base. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place
open Matrix MvPolynomial PrimeFiber PrimeLift Module
open scoped nonZeroDivisors
set_option maxHeartbeats 1800000

variable {K : Type} [Field K] {n : ℕ} {α : Type} [Fintype α]

abbrev reducePoly (φ : BaseRing →+* K) (p : polys BaseRing) :=
  cls (φ.mapMatrix model) (MvPolynomial.map φ p)

def gens (φ : BaseRing →+* K) (b : Fin n → polys BaseRing) :=
  Submodule.span K (Set.range fun i => reducePoly φ (b i))

theorem in_gens (φ : BaseRing →+* K) (b : Fin n → polys BaseRing) (i : Fin n) :
    reducePoly φ (b i) ∈ gens φ b := Submodule.subset_span ⟨i,rfl⟩

theorem generators (V : Submodule Frac (AlgebraAt genericData)) [Module.Finite Frac V] :
    ∃ b : Fin (finrank Frac V) → polys BaseRing, V ≤ gens ιB b := by
  let B := finBasis Frac V
  choose q h using fun i => Ideal.Quotient.mkₐ_surjective Frac (ideal genericData) (B i).val
  choose d nd b t using fun i => clear_coeff (R:=BaseRing) (q i)
  refine ⟨b,fun y hy => ?_⟩
  have a (i) : (B i).val ∈ gens ιB b := by
    have l := in_gens ιB b i
    unfold reducePoly at l
    rw [t,← MvPolynomial.smul_eq_C_mul,map_smul,show cls _ (q i)=_ from h i] at l
    have nz : ιB (d i) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BaseRing Frac)).mpr (nd i)
    simpa only [inv_smul_smul₀ nz] using (gens ιB b).smul_mem (ιB (d i))⁻¹ l
  have v : (⟨y,hy⟩:V) ∈ Submodule.span Frac (Set.range B) := by rw [B.span_eq]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at v
  obtain ⟨c,g⟩ := v
  have z : ∑ i, c i • (B i).val = y := by
    simpa only [map_sum,map_smul,Submodule.subtype_apply] using congrArg V.subtype g
  rw [← z]
  exact (gens ιB b).sum_mem fun i _ => (gens ιB b).smul_mem _ (a i)

theorem spread_one {q : polys BaseRing} {b : Fin n → polys BaseRing}
    (h : reducePoly ιB q ∈ gens ιB b) :
    ∃ F : BaseRing, F ≠ 0 ∧ ∀ (K : Type) [Field K] (φ : BaseRing →+* K),
      φ F ≠ 0 → reducePoly φ q ∈ gens φ b := by
  unfold gens at h
  rw [Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨u,t⟩ := h
  obtain ⟨d,g⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors BaseRing) u
  choose a e using g
  have t₀ (j) : ιB (a j) = ιB d * u j := by rw [show ιB (a j) = _ from e j,Algebra.smul_def]
  let r := ∑ i, C (a i) * b i
  have a₀ : MvPolynomial.map ιB (r - C d.val * q) ∈ ideal genericData := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change cls genericData _ = 0
    simp only [r,map_sub (MvPolynomial.map ιB),map_sum (MvPolynomial.map ιB),
      map_mul (MvPolynomial.map ιB),map_C]
    simp only [← MvPolynomial.smul_eq_C_mul,map_sub,map_sum,map_smul,t₀,mul_smul,← Finset.smul_sum]
    exact sub_eq_zero.mpr (congrArg (ιB d • ·) t)
  obtain ⟨f,nf,v⟩ := clear_ideal (K:=Frac) (U:=model) a₀
  refine ⟨f*d.val,mul_ne_zero nf (nonZeroDivisors.ne_zero d.property),?_⟩
  intro K _ φ j
  rw [map_mul,mul_ne_zero_iff] at j
  have m := Ideal.mem_map_of_mem (MvPolynomial.map φ) v
  rw [map_ideal] at m
  have l : cls (φ.mapMatrix model) (MvPolynomial.map φ (C f * (r-C d.val*q))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr m
  simp only [r,map_sub (MvPolynomial.map φ),map_sum (MvPolynomial.map φ),
    map_mul (MvPolynomial.map φ),map_C] at l
  simp only [← MvPolynomial.smul_eq_C_mul,map_smul,map_sub,map_sum] at l
  have z := sub_eq_zero.mp ((smul_eq_zero.mp l).resolve_left j.1)
  have y : φ d • reducePoly φ q ∈ gens φ b := by
    rw [← z]
    exact (gens φ b).sum_mem fun i _ => (gens φ b).smul_mem _ (in_gens φ b i)
  simpa only [inv_smul_smul₀ j.2] using (gens φ b).smul_mem (φ d)⁻¹ y

theorem spread {q : α → polys BaseRing} {b : Fin n → polys BaseRing}
    (h : ∀ i, reducePoly ιB (q i) ∈ gens ιB b) :
    ∃ F : BaseRing, F ≠ 0 ∧ ∀ (K : Type) [Field K] (φ : BaseRing →+* K),
      φ F ≠ 0 → ∀ i, reducePoly φ (q i) ∈ gens φ b := by
  choose f nf t using fun i => spread_one (h i)
  refine ⟨∏ i, f i,Finset.prod_ne_zero_iff.mpr (fun i _ => nf i),?_⟩
  intro K _ φ v i
  rw [map_prod,Finset.prod_ne_zero_iff] at v
  exact t i K φ (v i (Finset.mem_univ _))

end SP03.SymmetricCut.Place
end
