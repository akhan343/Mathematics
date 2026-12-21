module
public import SP03.TriangleEdge

/-! Three linear forms and four coupling columns at each colour. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


variable {R : Type} [Field R]
def lin (d y : I → R) (z : R) (e : E) (a : C) (q : E) :=
  if q=0 then front d y e 0 (a.1+1) 1 a.2
  else if q=1 then front d y e 1 a.1 1 a.2
  else pm R a.1*(d (ix (l e) 0)*z*coeff d e a 0 - front d y e 0 a.1 0 a.2) -
    (d (ix (r e) (a.1+1))*z*coeff d e a 1*pm R a.2 - front d y e 1 (a.1+1) 0 a.2)

def coupling (d : I → R) (e : E) (a : C) : Matrix E C R := of fun q b =>
  if q=0 then other d e 0 (a.1+1) 1 a.2 b
  else if q=1 then other d e 1 a.1 1 a.2 b
  else other d e 1 (a.1+1) 0 a.2 b - pm R a.1*other d e 0 a.1 0 a.2 b

def prod (x : Xs R) (e : E) (a b : C) := x (l e) b * x (r e) (a+b)

variable {d : D} {X : ComplexMat 3}
theorem proj0 (k : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X)
    (e : E) (s t τ : B) :
    front d (diagOf X) e s t 1 τ * coord d X e (s+t+1,τ) +
      ∑ z : C, other d e s t 1 τ z * prod (coord d X) e (s+t+1,τ) z = 0 := by
  have g (v : B) : across d (diagOf X) (coord d X) e s t 1 v=0 := by
    rw [← across_eq k h,iso (tr_ok h v)]
    rcases bits s with rfl|rfl <;> rcases bits t with rfl|rfl <;>
      simp [std_blocks,ix,(diff e).2.2]
  apply (mul_eq_zero.mp _).resolve_left (two_ne_zero : (2:ℂ)≠0)
  unfold prod
  rw [← project,g,g,mul_zero,add_zero]

theorem raw (k : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X)
    (e : E) (b v : B) :
    pm ℂ b * (d (ix (l e) 0) * band d (coord d X) e 0 b v -
      across d (diagOf X) (coord d X) e 0 b 0 v) -
    (d (ix (r e) (b+1)) * band d (coord d X) e 1 b (v+1) -
      across d (diagOf X) (coord d X) e 1 (b+1) 0 v) = 0 := by
  have g := sym_eq (tr_ok h v) (l e) 0 (r e) b
  rw [zero_add,pm1,bal,bal,gram_flip _ (ix (r e) _),across_eq k h,
    across_eq k h,upper k h,lower k h,add_zero,bx,neg_one_mul,← sub_eq_add_neg] at g
  exact g

theorem par (b : B) : 1+b+1=b ∧ 1+(b+1)=b := by revert b; decide
theorem band_proj (d : I → R) (x : Xs R) (e : E) (a : C) (u v : B) :
    band d x e u a.1 v+pm R a.2*band d x e u a.1 (v+1)=
      2*pm R (a.2*v)*coeff d e a u*x e a := by
  obtain ⟨s,t⟩ := a
  rcases bits v with rfl|rfl <;> rcases bits t with rfl|rfl <;>
    simp [band,bb] <;> ring

set_option maxHeartbeats 800000 in
theorem edge (k : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X)
    (e : E) (a : C) (q : E) :
    lin d (diagOf X) 1 e a q * coord d X e a +
      (coupling d e a *ᵥ prod (coord d X) e a) q=0 := by
  fin_cases q
  · simpa only [lin,coupling,of_apply,ite_true,Fin.zero_eta,Matrix.mulVec,dotProduct,
      zero_add,bx,Prod.mk.eta] using proj0 k h e 0 (a.1+1) a.2
  · change lin _ _ _ _ _ 1 * _ + (_ *ᵥ _) 1=0
    simpa only [lin,coupling,of_apply,ite_true,one_ne_zero,ite_false,Matrix.mulVec,dotProduct,
      (par a.1).1,Prod.mk.eta] using proj0 k h e 1 a.1 a.2
  · change lin _ _ _ _ _ 2 * _ + (_ *ᵥ _) 2=0
    have f := project d (diagOf X) (coord d X) e 0 a.1 0 a.2
    have g := project d (diagOf X) (coord d X) e 1 (a.1+1) 0 a.2
    have u := band_proj d (coord d X) e a 0 0
    have v := band_proj d (coord d X) e a 1 1
    have i := raw k h e a.1 0
    have j := raw k h e a.1 1
    simp only [zero_add,add_zero,(par a.1).2,Prod.mk.eta,bb,mul_zero,mul_one,pm0] at f g u v i j
    simp only [lin,coupling,of_apply,show (2:E)≠0 by decide,show (2:E)≠1 by decide,
      ite_false,Matrix.mulVec,dotProduct,prod,sub_mul,mul_assoc (pm ℂ a.1),
      Finset.sum_sub_distrib,← Finset.mul_sum]
    linear_combination (i+pm ℂ a.2*j + pm ℂ a.1*f - g -
      pm ℂ a.1*d (ix (l e) 0)*u + d (ix (r e) (a.1+1))*v)/2

end SP03.Triple.Triangle
