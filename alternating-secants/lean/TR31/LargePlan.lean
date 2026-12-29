module
public import TR31.Propagation

/-! Counts at the two hyperplane cuts. The parameters a and b are
the exterior degree and codimension before the second cut. -/
@[expose] public section
namespace TR31.Large

def wt (a b A B h w : ℕ) := A*(a*b+1)+B*(b+1)+h*w

def left (a b x y z h u : ℕ) :=
  x*(a*(b-1)+1)+(z+y)*b+h*u

def right (a b x y w t h v : ℕ) :=
  y*((a-1)*b+1)+x*a+w*(b+1)+t*(2*b+1)+h*v

/-- Split A ordinary tangent spaces into x avoiding and y containing
the new coordinate. Split B stars into z avoiding, w containing and
t pairs of containing ones. Each extra group splits into parts u,v. -/
structure Second (d a b A B h u v : ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ
  t : ℕ
  ordinary : x+y=A
  stars : z+w+2*t=B
  bound : a*b+1 ≤ d
  group : u+v ≤ 3*d
  room₀ : left a b x y z h u+(3*d)^2 ≤ (a+b-1).choose a
  room₁ : right a b x y w t h v+(3*d)^2 ≤ (a+b-1).choose (a-1)
  total : min ((a+b).choose a) (wt a b A B h (u+v)) ≤
    min ((a+b-1).choose a) (left a b x y z h u+t) +
    min ((a+b-1).choose (a-1)) (right a b x y w t h v+z)

/-- A and B are the two ungrouped tangent counts. The h triples
transfer one column each. The second summand uses exterior duality. -/
structure First (p q s : ℕ) where
  A : ℕ
  B : ℕ
  h : ℕ
  frames : A+B+3*h=s
  lhs : Second (p*q+1) p (q-1) A B h (3*(p*(q-2)+1)-1) (3*p)
  rhs : Second (p*q+1) q (p-1) B A h 0 (3*p+1)
  total : min ((p+q).choose p) (s*(p*q+1)) ≤
    min ((p+(q-1)).choose p) (wt p (q-1) A B h (3*(p*(q-2)+1)-1+3*p)) +
    min ((q+(p-1)).choose q) (wt q (p-1) B A h (0+(3*p+1)))

end TR31.Large
