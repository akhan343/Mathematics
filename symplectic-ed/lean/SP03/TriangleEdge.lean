module
public import SP03.TriangleRows

/-! The projected equations for products across two different edges. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


variable {R : Type} [Field R]
def front (d y : I → R) (e : E) (s t b τ : B) :=
  pm R (b*s)*y (ix (l e) s)*coeff d e (s+t+b,τ) (s+b) +
  pm R (b*(t+b))*coeff d e (s+t+b,τ) s*pm R τ*y (ix (r e) t)

def other (d : I → R) (e : E) (s t b τ : B) (z : C) :=
  let u := z.1+t+b
  pm R (b*u)*coeff d (r e) ((s+t+b,τ)+z) u*coeff d (l e) z t*pm R z.2

theorem sum_bit (f : B → R) : (∑ i,f i)=f 0+f 1 := by
  rw [show (Finset.univ : Finset B)={0,1} by decide, Finset.sum_pair (by decide : (0:B)≠1)]
theorem sum_col (f : C → R) : (∑ i,f i)=f (0,0)+f (0,1)+(f (1,0)+f (1,1)) := by
  simp only [Fintype.sum_prod_type,sum_bit]
theorem bb : (1:B)+1=0 := by decide

set_option maxHeartbeats 4000000 in
theorem project (d y : I → R) (x : Xs R) (e : E) (s t b τ : B) :
    across d y x e s t b 0 + pm R τ * across d y x e s t b 1 =
    2*(front d y e s t b τ * x e (s+t+b,τ) +
        ∑ z : C, other d e s t b τ z * (x (l e) z * x (r e) ((s+t+b,τ)+z))) := by
  have plus (a b c d : B) : ((a,b)+(c,d) : C)=(a+c,b+d) := rfl
  rcases bits s with rfl|rfl <;> rcases bits t with rfl|rfl <;>
    rcases bits b with rfl|rfl <;> rcases bits τ with rfl|rfl <;>
    simp only [across,front,band,sum_bit,sum_col,other,plus,bb,add_zero,zero_add,one_mul,
      mul_one,zero_mul,mul_zero,pm0,pm1] <;> ring

end SP03.Triple.Triangle
