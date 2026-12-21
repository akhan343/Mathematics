module
public import SP03.TriangleMinors

/-! Projection of the three equations inside each paired diagonal block. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


variable {R : Type} [Field R]

def diagTerm (d y : I → R) (z : R) (i : E) (q : B) :=
  if q=0 then y (ix i 0)*y (ix i 1)-z*z
  else (d (ix i 0)*z-y (ix i 0))*y (ix i 0)-(d (ix i 1)*z-y (ix i 1))*y (ix i 1)

def sqTerm (d : I → R) (e : E) (a : C) (q p : B) :=
  if q=0 then pm R a.1 * coeff d e a 0 * coeff d e a 1
  else pm R (a.1*p) * (coeff d e a 1 ^ 2 - coeff d e a 0 ^ 2)

def neutral (d y : I → R) (z : R) (f : Xs R) (i : E) (q : B) :=
  diagTerm d y z i q +
    ∑ a, (sqTerm d (r i) a q 0*f (r i) a + sqTerm d (l i) a q 1*f (l i) a)

def pairTerm (d : I → R) (e : E) (h q p : B) :=
  pm R (p+1) * (if q=0 then pm R h *
    (coeff d e (h,0) 0 * coeff d e (h,1) 1 + coeff d e (h,1) 0 * coeff d e (h,0) 1)
    else pm R (h*p) * 2 *
    (coeff d e (h,0) 1 * coeff d e (h,1) 1 - coeff d e (h,0) 0 * coeff d e (h,1) 0))

abbrev J := E × B
def pairs (d : I → R) : Matrix J J R := of fun i j =>
  (if j.1=r i.1 then pairTerm d j.1 j.2 i.2 0 else 0) +
  (if j.1=l i.1 then pairTerm d j.1 j.2 i.2 1 else 0)
def twin (x : Xs R) (j : J) := x j.1 (j.2,0)*x j.1 (j.2,1)

def inner (d y : I → R) (x : Xs R) (i : E) (q v : B) :=
  if q=0 then within d y x i 0 1 1 v - 1
  else d (ix i 0) * y (ix i 0) - within d y x i 0 0 0 v -
    (d (ix i 1) * y (ix i 1) - within d y x i 1 1 0 v)

variable {d : D} {X : ComplexMat 3}

theorem inner_zero (k : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X)
    (e : E) (q v : B) :
    inner d (diagOf X) (coord d X) e q v=0 := by
  unfold inner
  split
  · rw [← within_eq k h,iso (tr_ok h v)]
    simp [ix,std_blocks]
  · have t := sym_eq (tr_ok h v) e 0 e 0
    rw [bal,bal,self k h,self k h,within_eq k h,within_eq k h] at t
    simpa only [zero_add,pm0,pm1,one_mul,neg_one_mul,ite_true,sub_eq_add_neg] using t

set_option maxHeartbeats 1000000 in
theorem neutral_eq (k : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X)
    (e : E) (q : B) :
    neutral d (diagOf X) 1 (fun i a => coord d X i a ^ 2) e q=0 := by
  have t := inner_zero k h e q 0
  have u := inner_zero k h e q 1
  rcases bits q with rfl|rfl <;>
    simp only [neutral,diagTerm,sqTerm,inner,within,band,sum_bit,sum_col,bb,
      zero_add,add_zero,one_mul,mul_one,zero_mul,mul_zero,pm0,pm1,one_ne_zero,
      ite_false,ite_true] at t u ⊢ <;> linear_combination (t+u)/2

theorem pairs_apply (d : I → R) (x : J → R) (i : E) (q : B) :
    (pairs d *ᵥ x) (i,q) =
      ∑ h, (pairTerm d (r i) h q 0*x (r i,h)+pairTerm d (l i) h q 1*x (l i,h)) := by
  simp only [Matrix.mulVec,dotProduct,pairs,of_apply,Fintype.sum_prod_type,add_mul,
    ite_mul,zero_mul,Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.sum_comm] <;> simp

set_option maxHeartbeats 1000000 in
theorem pair_eq (k : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X) :
    pairs d *ᵥ twin (coord d X)=0 := by
  funext ⟨e,q⟩
  rw [pairs_apply]
  have t := inner_zero k h e q 0
  have u := inner_zero k h e q 1
  rcases bits q with rfl|rfl <;>
    simp only [Pi.zero_apply,pairTerm,twin,inner,within,band,sum_bit,bb,
      zero_add,add_zero,one_mul,mul_one,zero_mul,mul_zero,pm0,pm1,one_ne_zero,
      ite_false,ite_true] at t u ⊢ <;> linear_combination (t-u)/2

end SP03.Triple.Triangle
