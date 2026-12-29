module
public import TR31.LargePlan

/-!
# Arithmetic specification for repeated degree-preserving hyperplane cuts

The left child keeps the exterior degree. At each step the right child
reserves the z freely chosen simple vectors and orders the faces last.
-/
@[expose] public section
namespace TR31.Large

def cluster (p b : ℕ) := 3*(p*b+1)-1
def cost (p b A B h : ℕ) := wt p b A B h (cluster p b)
def grouped (p b y w t h : ℕ) := y*((p-1)*b+1)+w*(b+1)+t*(2*b+1)+h*(3*p)

inductive Chain (p h : ℕ) : ℕ → ℕ → ℕ → Prop
  | stop {b A B : ℕ} (hb : 4 ≤ b)
      (large : A*(p*b+1)+h*cluster p b+(3*p*b+1)^2 ≤ (p+b).choose p)
      (small : cost p b A B h+b*(3*p*b+1) ≤ (p+b).choose p) :
      Chain p h b A B
  | step {b A B x y z w t : ℕ} (hb : 5 ≤ b)
      (ordinary : x+y=A) (stars : z+w+2*t=B)
      (space : cost p (b-1) x (z+y) h+t ≤ (p+b-1).choose p)
      (large : grouped p b y w t h+((p-1)*b)^2 ≤ (p+b-1).choose (p-1))
      (small : right p b x y w t h (3*p)+(p-1)^2*b ≤ (p+b-1).choose (p-1))
      (total : right p b x y w t h (3*p)+z ≤ (p+b-1).choose (p-1))
      (next : Chain p h (b-1) x (z+y)) :
      Chain p h b A B

/-- The opposite second cut, with x = 0 and y equal to A.
The parameters A B are in the local order, i.e. opposite to the first cut. -/
structure CoPlan (p q A B h : ℕ) where
  z : ℕ
  w : ℕ
  t : ℕ
  stars : z+w+2*t=B
  leftRoom : (z+A)*(p-1)+(p-2)^2 ≤ (q+(p-1)-1).choose q
  large : A*((q-1)*(p-1)+1)+((q-1)*(p-1))^2 ≤ (q+(p-1)-1).choose (q-1)
  small : right q (p-1) 0 A w t h (3*p+1)+3*p*((q-1)*(p-1)) ≤
    (q+(p-1)-1).choose (q-1)
  total : min ((q+(p-1)).choose q) (wt q (p-1) A B h (3*p+1)) ≤
    min ((q+(p-1)-1).choose q) ((z+A)*(p-1)+t) +
    min ((q+(p-1)-1).choose (q-1)) (right q (p-1) 0 A w t h (3*p+1)+z)

structure ChainPlan (p q s : ℕ) where
  A : ℕ
  B : ℕ
  h : ℕ
  frames : A+B+3*h=s
  lhs : Chain p h (q-1) A B
  rhs : CoPlan p q B A h
  total : min ((p+q).choose p) (s*(p*q+1)) ≤
    cost p (q-1) A B h + min ((q+(p-1)).choose q) (wt q (p-1) B A h (3*p+1))

end TR31.Large
