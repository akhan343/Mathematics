module
public import RA18.HeightPolynomial
public import RA18.Height
@[expose] public section
/-! Coefficient-sum bounds for the polynomial elimination table and output.
These estimates use the input polynomials, before any choices in reduction. -/
open Finset Polynomial Matrix
noncomputable section
namespace RA18.Penalty

structure Size (R : Type) [CommRing R] where
  wt : R → ℕ
  zero : wt 0 = 0
  one : wt 1 = 1
  add (a b : R) : wt (a+b) ≤ wt a + wt b
  neg (a : R) : wt (-a) = wt a
  mul (a b : R) : wt (a*b) ≤ wt a * wt b

namespace Size

variable {R : Type} [CommRing R] (d : Size R)

lemma sub (a b : R) : d.wt (a-b) ≤ d.wt a + d.wt b := by
  rw [sub_eq_add_neg,← d.neg b]
  exact d.add _ _

lemma sum_bound {ι : Type} (s : Finset ι) (f : ι → R) :
    d.wt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, d.wt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [d.zero]
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (d.add _ _).trans (Nat.add_le_add_left ih _)

lemma prod_bound {ι : Type} (s : Finset ι) (f : ι → R) :
    d.wt (∏ i ∈ s, f i) ≤ ∏ i ∈ s, d.wt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [d.one]
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact (d.mul _ _).trans (Nat.mul_le_mul_left _ ih)

lemma det_bound {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ R) :
    d.wt A.det ≤ ∏ i, ∑ j, d.wt (A i j) := by
  rw [← det_transpose,det_apply,Fintype.prod_sum]
  apply le_trans (d.sum_bound _ _)
  refine sum_le_sum_of_injOn (fun σ : Equiv.Perm κ => (σ : κ → κ))
    Equiv.coe_fn_injective.injOn (subset_univ _) ?_ (fun _ _ _ => Nat.zero_le _)
  intro σ _
  have h (a : R) : d.wt (Equiv.Perm.sign σ • a) = d.wt a := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h,d.neg]
  rw [h]
  exact d.prod_bound _ _

def total (p : R[X]) := ∑ i ∈ p.support, d.wt (p.coeff i)

lemma total_monomial (n : ℕ) (a : R) :
    d.total (monomial n a) = d.wt a := by
  by_cases h : a = 0
  · simp [total,h,d.zero]
  rw [total,support_monomial n h,sum_singleton,coeff_monomial_same]

lemma total_add (p q : R[X]) :
    d.total (p+q) ≤ d.total p + d.total q := by
  let s := p.support ∪ q.support
  have eq (f : R[X]) (h : f.support ⊆ s) :
      d.total f = ∑ i ∈ s, d.wt (f.coeff i) := by
    refine sum_subset h fun i _ hi => ?_
    rw [notMem_support_iff.mp hi,d.zero]
  rw [eq _ support_add,eq _ subset_union_left,eq _ subset_union_right,← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact d.add _ _

lemma total_sum {ι : Type} (s : Finset ι) (f : ι → R[X]) :
    d.total (∑ i ∈ s, f i) ≤ ∑ i ∈ s, d.total (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [total]
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (d.total_add _ _).trans (Nat.add_le_add_left ih _)

lemma total_mul (p q : R[X]) :
    d.total (p*q) ≤ d.total p * d.total q := by
  calc
    _ = d.total ((∑ i ∈ p.support, monomial i (p.coeff i)) *
        (∑ j ∈ q.support, monomial j (q.coeff j))) := by
      rw [← p.as_sum_support,← q.as_sum_support]
    _ ≤ _ := by
      change _ ≤ (∑ i ∈ p.support, d.wt (p.coeff i)) * ∑ j ∈ q.support, d.wt (q.coeff j)
      rw [Finset.sum_mul,Finset.sum_mul]
      refine (d.total_sum _ _).trans (sum_le_sum fun i _ => ?_)
      rw [Finset.mul_sum,Finset.mul_sum]
      refine (d.total_sum _ _).trans (sum_le_sum fun j _ => ?_)
      rw [monomial_mul_monomial,total_monomial]
      exact d.mul _ _

def poly : Size R[X] where
  wt := d.total
  zero := by simp [total]
  one := by rw [← monomial_zero_one,d.total_monomial,d.one]
  add := d.total_add
  neg p := by simp [total,d.neg]
  mul := d.total_mul

def integer : Size ℤ where
  wt := Int.natAbs
  zero := rfl
  one := rfl
  add := Int.natAbs_add_le
  neg := Int.natAbs_neg
  mul a b := (Int.natAbs_mul a b).le


lemma wt_C (a : R) : d.poly.wt (C a) = d.wt a := d.total_monomial 0 _

lemma wt_X : d.poly.wt X = 1 := (d.total_monomial 1 1).trans d.one

lemma wt_pow_X (n : ℕ) : d.poly.wt (X^n) = 1 := by
  rw [← monomial_one_right_eq_X_pow]
  exact (d.total_monomial _ _).trans d.one

lemma wt_lift (p : R[X]) : d.poly.poly.wt (Polynomial.map C p) = d.poly.wt p := by
  change (∑ i ∈ (Polynomial.map C p).support,
    d.poly.wt ((Polynomial.map C p).coeff i)) = ∑ i ∈ p.support, d.wt (p.coeff i)
  rw [support_map_of_injective p Polynomial.C_injective]
  exact sum_congr rfl fun i _ => by rw [coeff_map,wt_C]

end Size

open Size

theorem output_row_bound {κ : Type} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℤ[X]) (L : ℕ) :
    Height.weight (output B L) ≤ ∏ i, (1 + ∑ j, Height.weight (B i j)) := by
  have hs := natTrailingDegree_mem_support_of_ne_zero (eliminant_ne B L)
  calc
    _ ≤ integer.poly.poly.wt (eliminant B L) :=
      single_le_sum (f := fun k => integer.poly.wt ((eliminant B L).coeff k))
        (fun _ _ => Nat.zero_le _) hs
    _ ≤ ∏ i, ∑ j, integer.poly.poly.wt (pencil B L i j) :=
      integer.poly.poly.det_bound _
    _ ≤ _ := by
      apply Finset.prod_le_prod
      intro i _
      calc
        _ ≤ ∑ j, ((if i = j then 1 else 0) + Height.weight (B i j)) := by
          apply sum_le_sum
          intro j _
          rw [pencil,Matrix.of_apply]
          apply (integer.poly.poly.sub _ _).trans
          rw [integer.wt_lift]
          refine Nat.add_le_add ?_ le_rfl
          split
          · rw [C_mul_X_pow_eq_monomial]
            exact (integer.poly.total_monomial L X).trans integer.wt_X |>.le
          · exact integer.poly.poly.zero.le
        _ = _ := by simp [sum_add_distrib]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Integer coefficient sum, for the input multivariate polynomials. -/
def coeffSum (p : Expr ι) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

def factor (g p : Expr ι) : ℕ :=
  1 + univ.sup (fun i =>
    coeffSum (MvPolynomial.pderiv i g) + coeffSum (MvPolynomial.pderiv i p))

def weightBound (g p : Expr ι) (d : ℕ) : ℕ :=
  (1 + coeffSum g * (factor g p) ^ fuel g d) ^ (d ^ Fintype.card ι)

def rowWeight (R : Row ι d) : ℕ := ∑ b, integer.poly.wt (R b)

lemma combine_bound (q : Expr ι) (f : (ι → ℕ) → Row ι d) (m : ι → ℕ)
    (M : ℕ) (h : ∀ u, rowWeight (f u) ≤ M) :
    rowWeight (combine q f m) ≤ coeffSum q * M := by
  calc
    _ ≤ ∑ b, ∑ k ∈ q.support, integer.poly.wt (C (q.coeff k) * f (m+k) b) :=
      sum_le_sum fun b _ => integer.poly.sum_bound _ _
    _ ≤ ∑ b, ∑ k ∈ q.support,
          (q.coeff k).natAbs * integer.poly.wt (f (m+k) b) := by
      refine sum_le_sum fun b _ => sum_le_sum fun k _ => ?_
      apply (integer.poly.mul _ _).trans
      rw [integer.wt_C]
      exact le_rfl
    _ ≤ _ := by
      rw [sum_comm,coeffSum,Finset.sum_mul]
      refine sum_le_sum fun k _ => ?_
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (h _)


lemma atom_bound (d : ℕ) (m : ι → ℕ) : rowWeight (atom d m) ≤ 1 := by
  by_cases h : ∃ b : Box ι d, (fun i => (b i).val) = m
  · obtain ⟨b,hb⟩ := h
    rw [rowWeight,sum_eq_single_of_mem b (mem_univ _)]
    · simp [atom,hb,integer.poly.one]
    intro c _ hn
    have hc : (fun i => (c i).val) ≠ m := by
      intro he
      exact hn (funext fun i => Fin.ext (congrFun (he.trans hb.symm) i))
    simp [atom,hc,integer.poly.zero]
  push Not at h
  simp [rowWeight,atom,h,integer.poly.zero]

lemma row_scale (R : Row ι d) (P : ℤ[X]) (hp : integer.poly.wt P = 1) :
    rowWeight (fun b => P * R b) ≤ rowWeight R := by
  refine sum_le_sum fun b _ => ?_
  apply (integer.poly.mul _ _).trans
  rw [hp,one_mul]

lemma row_sub (R S : Row ι d) :
    rowWeight (fun b => R b - S b) ≤ rowWeight R + rowWeight S := by
  simp only [rowWeight,← sum_add_distrib]
  exact sum_le_sum fun _ _ => integer.poly.sub _ _

lemma reduce_bound (g p : Expr ι) (d l : ℕ) (m : ι → ℕ) :
    rowWeight (reduceRow g p d l m) ≤ factor g p ^ l := by
  induction l generalizing m with
  | zero =>
    rw [reduceRow,pow_zero]
    exact atom_bound _ _
  | succ l ih =>
    rw [reduceRow]
    split
    next h =>
      let i := Classical.choose h
      let u := residual m i d
      let f := reduceRow g p d l
      let q := MvPolynomial.pderiv i g
      let s := MvPolynomial.pderiv i p
      have hs : coeffSum q + coeffSum s ≤ factor g p :=
        (le_sup (f := fun j => coeffSum (MvPolynomial.pderiv j g) +
          coeffSum (MvPolynomial.pderiv j p)) (mem_univ i)).trans (Nat.le_add_left _ 1)
      rw [pow_succ']
      apply le_trans _ (Nat.mul_le_mul_right _ hs)
      rw [add_mul]
      refine (row_sub (fun b => X * combine q f u b) (combine s f u)).trans ?_
      exact Nat.add_le_add ((row_scale _ X integer.wt_X).trans (combine_bound q f u _ ih))
        (combine_bound s f u _ ih)
    next _ =>
      have hp : 0 < factor g p := by unfold factor; omega
      exact (row_scale _ _ (integer.wt_pow_X _)).trans
        ((atom_bound _ _).trans (Nat.one_le_pow _ _ hp))

/-- A coefficient-sum estimate independent of all choices in reducing
the monomials and of the power of the regularization parameter. -/
theorem output_weight (g p : Expr ι) (d L : ℕ) :
    Height.weight (output (table g p d) L) ≤ weightBound g p d := by
  apply (output_row_bound _ _).trans
  calc
    _ ≤ ∏ _ : Box ι d, (1 + coeffSum g * factor g p ^ fuel g d) := by
      apply Finset.prod_le_prod
      intro b _
      exact Nat.add_le_add_left (combine_bound g (reduceRow g p d (fuel g d))
        (fun i => (b i).val) _ (reduce_bound _ _ _ _)) 1
    _ = _ := by simp [weightBound,Box]

#print axioms output_weight
end RA18.Penalty
