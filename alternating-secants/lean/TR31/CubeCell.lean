module
public import TR31.CubeAnchorWord

/-! Parameterized cubic residual tests with at most three nonempty initial blocks. -/

@[expose] public section
namespace TR31.CubeAnchor.Cell

def cuts (k r h t : ℕ) : ℕ :=
  if t = 0 then 0 else if t = 1 then k else if t = 2 then k+r else k+r+h

def height (k r h : ℕ) : ℕ :=
  if h ≠ 0 then 3 else if r ≠ 0 then 2 else if k ≠ 0 then 1 else 0

def counts (f u a b c d e v w : ℕ) : Counts :=
  fun t q =>
    if t = 0 then if q = 0 then f else if q = 2 then u else 0
    else if t = 1 then if q = 0 then a else if q = 1 then b else if q = 3 then c else 0
    else if t = 2 then if q = 0 then d else if q = 2 then e else 0
    else if t = 3 then if q = 0 then v else if q = 2 then w else 0
    else 0

def rows (k r h z : ℕ) : ℕ :=
  if h ≠ 0 then k*r*h
  else if r ≠ 0 then k*r*(2*z+k+r-2)/2
  else if k ≠ 0 then (k+z).choose 3 - z.choose 3
  else z.choose 3

def capacity (k r h z f u a b c d e v w : ℕ) : ℕ :=
  let n := k+r+h+z
  (3*n-8)*f + (2*n+k-6)*u + k*(3*a+b+2*c) + r*(3*d+2*e) + h*(3*v+2*w)

def order (k r h z f u a b c d e v w : ℕ) :=
  min (rows k r h z) (capacity k r h z f u a b c d e v w)

/-- The counts prescribe a target order. No generic upper bounds are assumed. -/
def Valid (k r h z f u a b c d e v w : ℕ) : Prop :=
  W (cuts k r h) (height k r h) (k+r+h+z) (counts f u a b c d e v w)
    (order k r h z f u a b c d e v w)

end TR31.CubeAnchor.Cell
