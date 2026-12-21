module
public import SP03.DiagonalLower
public import SP03.CentreExistence

/-! A single cleared central value equation valid on the entire rank stratum. -/
@[expose] public section
noncomputable section
namespace SP03

theorem PolyFn.power {f : ℂ → ℂ} (h : PolyFn f) (n : ℕ) :
    PolyFn fun t => (f t)^n := by
  obtain ⟨p,e⟩ := h
  exact ⟨p^n,fun t => by rw [Polynomial.eval_pow,e]⟩

theorem PolyFn.fill {f : ℂ → ℂ} (h : PolyFn f) (e : ∀ t : ℂ, t ≠ 0 → f t = 0) :
    f 0 = 0 := by
  by_contra n
  exact Set.infinite_univ (α:=ℂ) (((h.finite_zero n).insert 0).subset
    (fun t _ => (eq_or_ne t 0).imp_right (e t)))

namespace Series
open Polynomial
variable {m r d : ℕ}

abbrev DataPoly (m : ℕ) := MvPolynomial (Entry m) ℚ
abbrev Table (m d : ℕ) := Fin (d+1) → DataPoly m
def readTable (a : Table m d) (U : ComplexMat m) (y : ℂ) :=
  ∑ i, MvPolynomial.aeval (flat U) (a i) * y^i.val

theorem fraction_data (x : DataField m) :
    ∃ a b : DataPoly m, ∀ (v : Coords m) (φ : DataField m →+* ℂ),
      (∀ j, φ (dataVar m j) = v j) →
      MvPolynomial.aeval v b ≠ 0 ∧ φ x * MvPolynomial.aeval v b = MvPolynomial.aeval v a := by
  obtain ⟨a,b,bn,rfl⟩ := IsFractionRing.div_surjective (DataPoly m) x
  refine ⟨a,b,fun v φ e => ?_⟩
  rw [← data_eval φ e,← data_eval φ e,map_div₀]
  have nz := (map_ne_zero_iff φ φ.injective).mpr
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors bn)
  exact ⟨nz,div_mul_cancel₀ _ nz⟩

theorem generic_table (m r : ℕ) :
    ∃ A : Table m (centreCount m r), A (Fin.last _) ≠ 0 ∧
      ∀ U : ComplexMat m, AlgebraicIndependent ℚ (flat U) →
        ∀ Z : Centre U r, readTable A U (value U Z.val) = 0 := by
  classical
  obtain ⟨p,⟨np,hp⟩,deg⟩ := (central_minimum m r).1
  let d := centreCount m r
  choose a b t using fun i : Fin (d+1) => fraction_data (p.coeff i.val)
  let D := ∏ i, b i
  let A (i : Fin (d+1)) := a i * ∏ j ∈ Finset.univ.erase i, b j
  have clear (v : Coords m) (φ : DataField m →+* ℂ)
      (g : ∀ j, φ (dataVar m j) = v j) (i) :
      MvPolynomial.aeval v (A i) = φ (p.coeff i.val) * MvPolynomial.aeval v D := by
    simp only [A, D, map_mul, map_prod]
    rw [← (t i v φ g).2, mul_assoc,
      Finset.mul_prod_erase _ (fun l => MvPolynomial.aeval v (b l)) (Finset.mem_univ i)]
  refine ⟨A,?_,?_⟩
  · obtain ⟨U,l,_⟩ := witnesses m
    obtain ⟨φ,g⟩ := embed_data l
    have v : MvPolynomial.aeval (flat U) D ≠ 0 := by
      unfold D
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (t i _ φ g).1
    have w : φ (p.coeff (Fin.last d).val) ≠ 0 := by
      have e : (Fin.last d).val = p.natDegree := deg.symm
      rw [e]
      exact (map_ne_zero_iff φ φ.injective).mpr (leadingCoeff_ne_zero.mpr np)
    intro z
    exact mul_ne_zero w v ((clear _ φ g (Fin.last d)).symm.trans (by rw [z,map_zero]))
  · intro U l z
    obtain ⟨φ,g⟩ := embed_data l
    let := φ.toAlgebra
    have B := (relation_iff _ _ _).mp hp
    have G : (algebraMap (DataField m) ℂ).mapMatrix (genericMatrix m) = U :=
      Matrix.ext fun x y => g (x,y)
    rw [G] at B
    have r0 : (p.map φ).eval (value U z.val)=0 := B z
    rw [eval_map, eval₂_eq_sum_range, deg, Finset.sum_range] at r0
    unfold readTable
    calc
      _ = (∑ i : Fin (d+1), φ (p.coeff i.val) * value U z.val ^ i.val) *
            MvPolynomial.aeval (flat U) D := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [clear _ φ g]; ring
      _ = 0 := by rw [r0,zero_mul]

theorem universal_table (h : r ≤ m) :
    ∃ A : Table m (centreCount m r), A (Fin.last _) ≠ 0 ∧
      ∀ U Z : ComplexMat m, central U Z → Z.rank = r → readTable A U (value U Z) = 0 := by
  obtain ⟨A,n,e⟩ := generic_table m r
  obtain ⟨V,l,_⟩ := witnesses m
  obtain ⟨Y⟩ := centre_nonempty l h
  refine ⟨A,n,fun U Z c z => ?_⟩
  obtain ⟨P,Q,u,v,g₀,g₁,_,q₁,w⟩ := centre_path Y.property.1 c (Y.property.2.trans z.symm)
  have ip : ∀ i, PolyFn fun t => flat (P t) i := fun i => u i.1 i.2
  have b : PolyFn fun t => readTable A (P t) (value (P t) (Q t)) :=
    PolyFn.sum fun i => (poly_aeval ip (A i)).mul ((u.objective v).power i.val)
  rw [← g₁,← q₁]
  by_contra k
  exact independent_infinite ip (by rwa [g₀]) ((b.finite_zero k).subset
    (fun t ht => e (P t) ht ⟨Q t,(w t).1,(w t).2.trans Y.property.2⟩))

end Series
end SP03
end
