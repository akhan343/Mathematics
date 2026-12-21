module
public import SP03.TwoBox

/-! Polynomial identities for the aggregated two-plane tensor. -/
@[expose] public section
namespace SP03.Two.Box
variable {R : Type*} [CommRing R]

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def middle (z u v : R) := 2*z^2-2*z+1+2*(u+v)*z+u*v-u-v
def lastCell (w x y : R) := w+(x+y)^2+x+y+x*y*(x+y)

/-- Aggregated pivot weights, in order a, b, tied, a then b, b then a. -/
def kernel (z u v : R) : List (List R) :=
  let f := z+u
  let g := z+v
  let h := z+u+v
  let w := middle z u v
  [[f*g*h, z*f*h, f*h, (1+v)*f*h, (1-v)*f*h],
   [z*g*h, z*f*g, z*g, (1+v)*z*g, (1-v)*z*g],
   [g*h, z*f, w, w+v^2+v, w+v^2-v],
   [(1+u)*g*h, (1+u)*z*f, w+u^2+u, lastCell w u v, lastCell w u (-v)],
   [(1-u)*g*h, (1-u)*z*f, w+u^2-u, lastCell w (-u) v, lastCell w (-u) (-v)]]

/-- The columns scaled by 2 D_i (b-a)^2 at s=1. -/
def col₀ (a b : R) : List R :=
  let u := b-a
  let h := a+b-1
  [-4*b*h*u^2+8*a*b*u, -4*a*h*u^2-8*a*b*u, -8*a*b*(u^2-1),
     2*b*h*u-4*a*b, -2*a*h*u-4*a*b]

def col₁ (a b : R) : List R :=
  let u := b-a
  [-2*u, 2*u, 2*(u^2-1), 1, 1]

def innerProduct (v w : List R) := (List.zipWith (· * ·) v w).sum
def bilinear (M : List (List R)) (v w : List R) :=
  innerProduct v (M.map (innerProduct w))

def powers (n : ℕ) (a b : R) : List R :=
  (basis n).map fun (i,j) => a^i*b^j + if i = j then 0 else a^j*b^i

def eval (M : Table) (n m : ℕ) (a b c d : R) :=
  bilinear (M.map fun L => L.map (Int.cast (R:=R))) (powers n a b) (powers m c d)

theorem linearBasis : basis 1 = [(0,0),(0,1),(1,1)] := by decide
theorem quarticBasis : basis 4 =
    [(0,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,2),(1,3),(1,4),
     (2,2),(2,3),(2,4),(3,3),(3,4),(4,4)] := by decide

theorem tensor11 (a b c d : R) :
    bilinear (kernel (a+c) (b-a) (d-c)) (col₁ a b) (col₁ c d) =
      4*(b-a)^2*(d-c)^2*eval K11 1 1 a b c d := by
  norm_num [kernel, col₀, col₁, eval, K11, bilinear, innerProduct, middle, lastCell,
    powers, linearBasis, quarticBasis, List.zipWith, List.sum_cons]
  ring

theorem tensor01 (a b c d : R) :
    bilinear (kernel (a+c) (b-a) (d-c)) (col₀ a b) (col₁ c d) =
      4*(b-a)^2*(d-c)^2*eval K01 4 1 a b c d := by
  norm_num [kernel, col₀, col₁, eval, K01, bilinear, innerProduct, middle, lastCell,
    powers, linearBasis, quarticBasis, List.zipWith, List.sum_cons]
  ring

theorem tensor00 (a b c d : R) :
    bilinear (kernel (a+c) (b-a) (d-c)) (col₀ a b) (col₀ c d) =
      4*(b-a)^2*(d-c)^2*eval K00 4 4 a b c d := by
  norm_num [kernel, col₀, col₁, eval, K00, bilinear, innerProduct, middle, lastCell,
    powers, linearBasis, quarticBasis, List.zipWith, List.sum_cons]
  ring

end SP03.Two.Box
