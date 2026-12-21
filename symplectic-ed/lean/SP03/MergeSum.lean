module
public import SP03.MergeGrid

/-! Assembly of the triangular sum with a common modulus. Each off-diagonal contribution has weight two. -/
@[expose] public section
namespace SP03.Merge
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000


def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumTo f n + f n

theorem addTo {f : ℕ → ℕ} {n a b : ℕ} (h : sumTo f n = a) (e : f n = b) :
    sumTo f (n+1) = a+b := congrArg₂ Nat.add h e

theorem start (f : ℕ → ℕ) : sumTo f 0 = 0 := rfl

def column (r i : ℕ) := 2*sumTo (test r i) i + test r i i

theorem lastEntry {r i a b : ℕ} (h : sumTo (test r i) i = a) (e : test r i i = b) :
    column r i = 2*a+b := congrArg₂ Nat.add (congrArg (2*·) h) e

def exponent (r : ℕ) : ℕ := 2*(r*(8-r) - r*(r-1)/2)+1

def total (r : ℕ) := sumTo (column r) (planes r).length

def output (r : ℕ) := total r % (radix^(exponent r+1))

def digit (r : ℕ) := output r / radix^(exponent r)

def clean (r : ℕ) := output r % radix^(exponent r) = 0

theorem report {r n a c : ℕ} (sz : (planes r).length = n)
    (h : sumTo (column r) n = a)
    (t : a % (radix^(exponent r+1)) = c * radix^(exponent r))
    (d : 0 < radix^(exponent r)) : clean r ∧ digit r = c := by
  unfold clean digit output total
  rw [sz,h,t,Nat.mul_mod_left, Nat.mul_div_cancel _ d]
  exact ⟨rfl,rfl⟩

end SP03.Merge
