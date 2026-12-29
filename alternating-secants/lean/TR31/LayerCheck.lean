module
public import TR31.LargePlan

/-!
# Finite certificates for two hyperplane cuts

Each of the four terminal lists is separated into large groups, a medium
layer and free lines. All tests use bounded arithmetic on natural numbers.
-/

@[expose] public section
namespace TR31.Layered
open Large

def fast (n k : ℕ) :=
  let j := min k (n-k)
  if k ≤ n then n.descFactorial j / j.factorial else 0

theorem fast_eq (n k : ℕ) : fast n k = n.choose k := by
  unfold fast
  dsimp
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk,← Nat.choose_eq_descFactorial_div_factorial]
    rcases min_choice k (n-k) with h|h
    · rw [h]
    · rw [h,Nat.choose_symm hk]
  · rw [ite_eq_right hk,Nat.choose_eq_zero_of_lt (by omega)]

def clip (m w : ℕ) := if m < w then w else 0

def bound (R D m x y z w t h X Y Z W T H : ℕ) : Bool :=
  let total := fun d => x*clip d X+y*clip d Y+z*clip d Z+w*clip d W+t*clip d T+h*clip d H
  decide ((x = 0 ∨ X ≤ D) ∧ (y = 0 ∨ Y ≤ D) ∧ (z = 0 ∨ Z ≤ D) ∧
    (w = 0 ∨ W ≤ D) ∧ (t = 0 ∨ T ≤ D) ∧ (h = 0 ∨ H ≤ D) ∧
    total m + (D-1)^2 ≤ R ∧ total 1 + (m-1)*(D-1) ≤ R)

structure Split where
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ
  t : ℕ
  D : ℕ
  m : ℕ
  D' : ℕ
  m' : ℕ

def approved (a b A B h u v : ℕ) (r : Split) : Bool :=
  let L := fast (a+b-1) a
  let R := fast (a+b-1) (a-1)
  decide (r.x+r.y=A ∧ r.z+r.w+2*r.t=B) &&
    bound L r.D r.m r.x r.y r.z r.w r.t h (a*(b-1)+1) b b 0 1 u &&
    bound R r.D' r.m' r.x r.y r.z r.w r.t h a ((a-1)*b+1) 1 (b+1) (2*b+1) v &&
    decide (min (fast (a+b) a) (wt a b A B h (u+v)) ≤
      min L (left a b r.x r.y r.z h u+r.t) + min R (right a b r.x r.y r.w r.t h v+r.z))

structure Plan where
  A : ℕ
  B : ℕ
  h : ℕ
  l : Split
  r : Split

def accepts (p q s : ℕ) (c : Plan) : Bool :=
  let u := 3*(p*(q-2)+1)-1
  let v := 3*p
  decide (c.A+c.B+3*c.h=s) &&
    approved p (q-1) c.A c.B c.h u v c.l &&
    approved q (p-1) c.B c.A c.h 0 (3*p+1) c.r &&
    decide (min (fast (p+q) p) (s*(p*q+1)) ≤
      min (fast (p+(q-1)) p) (wt p (q-1) c.A c.B c.h (u+v)) +
      min (fast (q+(p-1)) q) (wt q (p-1) c.B c.A c.h (0+(3*p+1))))

end TR31.Layered
