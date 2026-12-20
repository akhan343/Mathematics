module
public import MF25.Main
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.Transcendental.Lindemann.Theorem

/-! A concrete excluded coefficient vector, with Euclidean separation. -/
@[expose] public noncomputable section
namespace MF25
open Polynomial

theorem root_irred (n : ℕ) (hn : 0 < n) : Irreducible (X^n - C 2 : ℚ[X]) := by
  have hm := monic_X_pow_sub_C (2 : ℤ) hn.ne'
  have hi : Irreducible (X^n - C 2 : ℤ[X]) := by
    apply irreducible_of_eisenstein_criterion
      ((Ideal.span_singleton_prime (by decide : (2:ℤ) ≠ 0)).mpr Int.prime_two)
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
      decide
    · intro i hi
      rw [degree_X_pow_sub_C hn] at hi
      have lt : i < n := by exact_mod_cast hi
      rw [coeff_sub,coeff_X_pow,ite_eq_right lt.ne,coeff_C,Ideal.mem_span_singleton]
      split <;> norm_num
    · rw [degree_X_pow_sub_C hn]; exact_mod_cast hn
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,
          coeff_sub,coeff_X_pow,ite_eq_right hn.ne,coeff_C_zero]
      decide
    · exact hm.isPrimitive
  have two : C 2 = (2 : ℚ[X]) := by rw [← one_add_one_eq_two, map_add,map_one,one_add_one_eq_two]
  rw [two]
  simpa using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi

def root (r : ℕ) : ℝ := (2 : ℝ) ^ ((↑(r+1 : ℕ) : ℝ)⁻¹)
def witness (r : ℕ) : Vec r := fun i => Real.exp (root r ^ (i : ℕ))

theorem independent (r : ℕ) : AlgebraicIndependent ℚ (witness r) := by
  let a : ℂ := root r
  have he : a^(r+1) = 2 := by
    have h : root r ^ (r+1) = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
    unfold a; exact_mod_cast h
  have ha : aeval a (X^(r+1) - C 2 : ℚ[X]) = 0 := by simp [he]
  have hm := monic_X_pow_sub_C (2 : ℚ) (Nat.succ_ne_zero r)
  have hi : IsIntegral ℚ a := ⟨_,hm,ha⟩
  have hd : (minpoly ℚ a).natDegree = r+1 := by
    rw [← minpoly.eq_of_irreducible_of_monic (root_irred _ (Nat.succ_pos r)) ha hm,
      natDegree_X_pow_sub_C]
  have hl := linearIndependent_pow (K:=ℚ) a
  rw [hd] at hl
  let u : Fin (r+1) → integralClosure ℚ ℂ := fun i => ⟨a ^ (i:ℕ), hi.pow _⟩
  have hu : LinearIndependent ℚ u :=
    LinearIndependent.of_comp (integralClosure ℚ ℂ).val.toLinearMap hl
  have hu' : LinearIndependent ℕ u := hu.restrict_scalars (by simp [Function.Injective])
  have h := (TauCeti.algebraicIndependent_exp u hu').restrictScalars
    (algebraMap ℚ (integralClosure ℚ ℂ)).injective
  apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  simpa [u,a,witness,Function.comp_def,Complex.ofReal_exp] using h

theorem excluded {m r : ℕ} (hm : 19 ≤ m) (hr : m*(m-1) ≤ r) :
    witness r (Fin.last r) ≠ 0 ∧ witness r ∉ closure (outputs m r) := by
  obtain ⟨q,qn,van⟩ := equation hm hr
  refine ⟨(independent r).ne_zero _,fun h => qn (algebraicIndependent_iff.mp (independent r) q ?_)⟩
  let P := MvPolynomial.map (algebraMap ℚ ℝ) q
  have incl : closure (outputs m r) ⊆ {y | MvPolynomial.eval y P = 0} := by
    apply closure_minimal _ (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)
    intro y hy
    exact (convert_eval y q).trans (van y hy)
  rw [← convert_eval]
  exact incl h

def euclidean (r : ℕ) : EuclideanSpace ℝ (Fin (r+1)) ≃ₜ Vec r :=
  PiLp.homeomorph 2 (fun _ => ℝ)

theorem separation {m r : ℕ} (hm : 19 ≤ m) (hr : m*(m-1) ≤ r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ outputs m r,
      ε ≤ dist ((euclidean r).symm (witness r)) ((euclidean r).symm y) := by
  by_contra! h
  apply (excluded hm hr).2
  have sub : (euclidean r).symm (witness r) ∈ closure ((euclidean r).symm '' outputs m r) := by
    apply Metric.mem_closure_iff.mpr
    intro ε pos
    obtain ⟨y,hy,lt⟩ := h ε pos
    exact ⟨_,⟨y,hy,rfl⟩,lt⟩
  simpa [Set.image_image,Function.comp_def] using
    image_closure_subset_closure_image (euclidean r).continuous (Set.mem_image_of_mem _ sub)

theorem explicit_counterexample :
    witness 342 (Fin.last 342) ≠ 0 ∧ witness 342 ∉ closure (outputs 19 342) :=
  excluded (by decide) (by decide)

end MF25
