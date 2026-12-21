module
public import SP03.TriangleInner

/-! The opposite-half products. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


variable {R : Type} [Field R]

def mixL (d : I → R) (e : E) (τ t : B) :=
    coeff d e (0,t) 0 * coeff d e (1,t+τ) 0 +
    coeff d e (0,t) 1 * coeff d e (1,t+τ) 1

def mixR (d : I → R) (e : E) (τ t : B) :=
    pm R τ * (coeff d e (0,t) 0 * coeff d e (1,t+τ) 1 +
    coeff d e (0,t) 1 * coeff d e (1,t+τ) 0)

def mixed (d : I → R) (τ : B) : Matrix E J R := of fun i j =>
  (if j.1=r i then mixR d j.1 τ j.2 else 0) + (if j.1=l i then mixL d j.1 τ j.2 else 0)
def alt (x : Xs R) (τ : B) (j : J) := x j.1 (0,j.2)*x j.1 (1,j.2+τ)

theorem mixed_apply (d : I → R) (τ : B) (x : J → R) (i : E) :
    (mixed d τ *ᵥ x) i =
      ∑ h, (mixR d (r i) τ h*x (r i,h)+mixL d (l i) τ h*x (l i,h)) := by
  simp only [Matrix.mulVec,dotProduct,mixed,of_apply,Fintype.sum_prod_type,add_mul,
    ite_mul,zero_mul,Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.sum_comm] <;> simp

variable {d : D} {X : ComplexMat 3}

theorem inner_cross (k : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X)
    (e : E) (v : B) :
    within d (diagOf X) (coord d X) e 0 1 0 v=0 := by
  have t := sym_eq (tr_ok h v) e 0 e 1
  rw [bb,zero_add,bal,self k h,within_eq k h] at t
  simp only [pm1,zero_ne_one,ite_false,mul_zero,zero_sub,neg_one_mul,neg_neg] at t
  exact add_self_eq_zero.mp t

set_option maxHeartbeats 1000000 in
theorem mixed_eq (k : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X) (τ : B) :
    mixed d τ *ᵥ alt (coord d X) τ=0 := by
  funext e
  rw [mixed_apply]
  have t := inner_cross k h e 0
  have u := inner_cross k h e 1
  rcases bits τ with rfl|rfl <;>
    simp only [Pi.zero_apply,mixR,mixL,alt,within,band,sum_bit,bb,
      zero_add,add_zero,zero_mul,pm0,pm1,zero_ne_one,
      ite_false] at t u ⊢
  · linear_combination (t+u)/2
  · linear_combination (t-u)/2

theorem atPairs (s : Place) : Match s (pairs s.d) (pairs sample) := by
  have w (e h q b) : At s (pairTerm s.d e h q b) (pairTerm sample e h q b) := by
    unfold pairTerm
    refine (At.pm s _).mul ?_
    split
    · exact (At.pm s _).mul (((atC s _ _ _).mul (atC s _ _ _)).add
        ((atC s _ _ _).mul (atC s _ _ _)))
    · have v : At s 2 2 := by simpa using At.nat s 2
      exact ((At.pm s _).mul v).mul (((atC s _ _ _).mul (atC s _ _ _)).sub
        ((atC s _ _ _).mul (atC s _ _ _)))
  intro i j
  simp only [pairs,of_apply]
  apply At.add <;> split <;> first | exact w _ _ _ _ | exact At.zero _

theorem atMixed (s : Place) (τ : B) : Match s (mixed s.d τ) (mixed sample τ) := by
  intro i j
  simp only [mixed,of_apply]
  apply At.add
  · split
    · exact (At.pm s _).mul (((atC s _ _ _).mul (atC s _ _ _)).add
        ((atC s _ _ _).mul (atC s _ _ _)))
    · exact At.zero _
  · split
    · exact ((atC s _ _ _).mul (atC s _ _ _)).add ((atC s _ _ _).mul (atC s _ _ _))
    · exact At.zero _

end SP03.Triple.Triangle
