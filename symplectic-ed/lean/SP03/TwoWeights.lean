module
public import SP03.TwoTensor
public import SP03.TwoPivot

/-! The entrywise pivot formula with the global sign and denominator removed. -/
@[expose] public section
namespace SP03.Two.Box
variable {K : Type*} [Field K]

def four (B C D X Y Z : K) :=
  B*C*D + (1-X)*C*D + (1-X)*(1-Y)*D + (1-X)*(1-Y)*(1-Z)

def tied (z u v : K) :=
  four (z+v) (z+u) (z+u+v) (z+u+v) (z+u) (z+v)

def splitRight (z u v : K) :=
  four (z+u) (z+v) (z+u+v) (z+u) z (z+u+v)

def separate (z u v : K) :=
  four (z+u) (z+v) (z+u+v) z (z+u) (z+v)

def ordered (z u v : K) :=
  (v*separate z u v - u*separate z v u)/(v-u)

theorem order_formula (z u v : K) (e : v ≠ u) :
    ordered z u v = lastCell (middle z u v) u v := by
  unfold ordered
  apply (div_eq_iff (sub_ne_zero.mpr e)).mpr
  unfold lastCell middle separate four
  ring

def pairCell (second partner : K) := second + (1-partner)

/-- In a tied cell the tensor partner reverses both lists. The last two rows
and columns use the two possible orders of the singleton cells. -/
def fromPivots (z u v : K) : List (List K) :=
  let f := z+u
  let g := z+v
  let h := z+u+v
  [[f*g*h, z*f*h, pairCell g g*f*h, pairCell g z*f*h, pairCell z g*f*h],
   [z*g*h, z*f*g, pairCell h h*z*g, pairCell h f*z*g, pairCell f h*z*g],
   [pairCell f f*g*h, pairCell h h*z*f, tied z u v, splitRight z u v, splitRight g u (-v)],
   [pairCell f z*g*h, pairCell h g*z*f, splitRight z v u, ordered z u v, ordered g u (-v)],
   [pairCell z f*g*h, pairCell g h*z*f, splitRight f v (-u),
    ordered f (-u) v, ordered h (-u) (-v)]]

theorem pivot_matrix (z u v : K) (e : v ≠ u) (h : v ≠ -u) :
    fromPivots z u v = kernel z u v := by
  have t : -v ≠ u := fun w => h (by rw [← w, neg_neg])
  simp only [fromPivots, kernel, order_formula _ _ _ e, order_formula _ _ _ t,
    order_formula _ _ _ h, order_formula _ _ _ (show -v ≠ -u from fun h => e (neg_injective h)),
    List.cons.injEq, and_true, true_and, pairCell, tied, splitRight, four, middle, lastCell]
  split_ands <;> ring

def column (a b N R : K) :=
  let J := edge 1 (a+b)*(N-R)
  let A := edge 1 (2*a)*ordinary 1 (a+b)*N + edge 1 (b-a)*J
  let B := edge 1 (2*b)*ordinary 1 (a+b)*N + edge 1 (a-b)*J
  [A, B, ordinary 1 (b-a)*ordinary 1 (a-b)*J,
    A*edge 1 (2*(b-a)), B*edge 1 (2*(a-b))]

variable [CharZero K]

theorem column_zero (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (hh : a+b ≠ 0) (hu : b ≠ a) :
    (column a b 1 0).map (fun t => 2*(4*a*b*(a+b))*(b-a)^2*t) = col₀ a b := by
  have := sub_ne_zero.mpr hu
  simp only [column, ordinary, edge, List.map_cons, List.map_nil, col₀, List.cons.injEq, and_true]
  rw [← neg_sub b a]
  split_ands <;> field_simp <;> ring

theorem column_one (a b : K) (hh : a+b ≠ 0) (hu : b ≠ a) :
    (column a b 0 1).map (fun t => 2*(a+b)*(b-a)^2*t) = col₁ a b := by
  have := sub_ne_zero.mpr hu
  simp only [column, ordinary, edge, List.map_cons, List.map_nil, col₁, List.cons.injEq,
    and_true, mul_zero, zero_add]
  rw [← neg_sub b a]
  split_ands <;> field_simp <;> ring

end SP03.Two.Box
