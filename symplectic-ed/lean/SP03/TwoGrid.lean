module
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Vandermonde projection with a total-degree bound, including grids of unequal sizes. -/
@[expose] public section
noncomputable section
namespace SP03.Two
open Finset
variable {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

def vandermonde (S : Finset K) (x : K) := ∏ y ∈ S.erase x, (x-y)

theorem one_grid (S : Finset K) (n : ℕ) (h : n < S.card) :
    (∑ x ∈ S, x^n / vandermonde S x) = if S.card - 1 = n then 1 else 0 := by
  have g : (Polynomial.X ^ n : Polynomial K).degree < ↑S.card := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast h
  simpa [vandermonde, Polynomial.coeff_X_pow] using
    (Lagrange.coeff_eq_sum (Set.injOn_id (S : Set K)) g).symm

theorem grid_monomial (S : ι → Finset K) (d n : ι →₀ ℕ)
    (size : ∀ i, (S i).card = d i + 1) (le : ∑ i, n i ≤ ∑ i, d i) :
    (∑ x ∈ Fintype.piFinset S, (∏ i, x i ^ n i) / (∏ i, vandermonde (S i) (x i))) =
      if n = d then 1 else 0 := by
  rw [show (∑ x ∈ Fintype.piFinset S, (∏ i, x i ^ n i) / (∏ i, vandermonde (S i) (x i))) =
       ∏ i, ∑ x ∈ S i, x ^ n i / vandermonde (S i) x by
      rw [prod_univ_sum S (fun i x => x ^ n i / vandermonde (S i) x)]
      simp only [prod_div_distrib]]
  split
  · next h =>
    subst n
    exact prod_eq_one fun i _ => by rw [one_grid _ _ (by rw [size]; omega), size]; simp
  · next h =>
    have small : ∃ i, n i < d i := by
      by_contra! e
      apply h
      ext i
      apply le_antisymm _ (e i)
      by_contra! g
      exact le.not_gt (sum_lt_sum (fun j _ => e j) ⟨i, mem_univ _, g⟩)
    obtain ⟨i, hi⟩ := small
    apply prod_eq_zero (mem_univ i)
    rw [one_grid _ _ (by rw [size]; omega), size]
    simp [hi.ne']

theorem grid_coefficient (S : ι → Finset K) (d : ι →₀ ℕ) (P : MvPolynomial ι K)
    (size : ∀ i, (S i).card = d i + 1) (le : P.totalDegree ≤ ∑ i, d i) :
    (∑ x ∈ Fintype.piFinset S, MvPolynomial.eval x P / ∏ i, vandermonde (S i) (x i)) =
      P.coeff d := by
  simp only [MvPolynomial.eval_eq', div_eq_mul_inv, sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ n ∈ P.support, if n=d then P.coeff n else 0 := by
      refine sum_congr rfl fun n hn => ?_
      have h := (MvPolynomial.le_totalDegree hn).trans le
      rw [Finsupp.sum_fintype _ _ (by simp)] at h
      simp only [mul_assoc, ← mul_sum]
      have t := grid_monomial S d n size h
      simp only [div_eq_mul_inv] at t
      rw [t]
      split <;> simp
    _ = _ := by
      rw [sum_ite_eq']
      simp [MvPolynomial.mem_support_iff]
      exact Eq.symm

/-- For grids scaled by t the denominator has a common power t^N.
If the order-j coefficient is polynomial of total degree at most j in
the grid coordinates, every negative Laurent coefficient cancels.
The top coefficient only needs the indicated monomial of the order-N jet. -/
theorem grid_limit (S : ι → Finset K) (d : ι →₀ ℕ) (N : ℕ)
    (size : ∀ i, (S i).card = d i + 1) (bound : ∑ i, d i = N)
    (A : (ι → K) → Polynomial K) (P : ℕ → MvPolynomial ι K)
    (jet : ∀ j ≤ N, ∀ x ∈ Fintype.piFinset S, (A x).coeff j = MvPolynomial.eval x (P j))
    (deg : ∀ j ≤ N, (P j).totalDegree ≤ j) :
    let Q := ∑ x ∈ Fintype.piFinset S, A x *
      Polynomial.C (∏ i, vandermonde (S i) (x i))⁻¹
    (∀ j < N, Q.coeff j = 0) ∧ Q.coeff N = (P N).coeff d := by
  let Q := ∑ x ∈ Fintype.piFinset S, A x *
      Polynomial.C (∏ i, vandermonde (S i) (x i))⁻¹
  have h (j : ℕ) (hj : j ≤ N) : Q.coeff j = (P j).coeff d := by
    unfold Q
    rw [Polynomial.finsetSum_coeff, ← grid_coefficient S d (P j) size
      ((deg j hj).trans (hj.trans_eq bound.symm))]
    refine sum_congr rfl fun x hx => ?_
    rw [Polynomial.coeff_mul_C, jet j hj x hx, div_eq_mul_inv]
  refine ⟨fun j hj => (h j hj.le).trans ?_, h N le_rfl⟩
  apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
  have t : ∑ i ∈ d.support, d i = ∑ i, d i := by
    exact Finsupp.sum_fintype d (fun _ a => a) (by simp)
  rw [t, bound]
  exact lt_of_le_of_lt (deg j hj.le) hj

end SP03.Two
end
