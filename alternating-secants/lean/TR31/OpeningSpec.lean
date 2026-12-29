module
public import TR31.OrbitNode
public import TR31.LayerCheck

/-! # The first cut with two avoiding frames sharing all but two axes -/

@[expose] public section
namespace TR31.Opening
open Node

/-- A mask agrees with the head except in at most one occupied position. -/
def near (x a : ℕ) :=
  let m := x ^^^ (x &&& a)
  m == 0 || m == 2^m.log2

def within (x a : ℕ) := (x &&& a) == x

def other (p : ℕ) := full (p-2) ||| 2^p ||| 2^(p+1)

def horizontal (p x : ℕ) := near x (full p) || near x (other p)

def vertical (p x : ℕ) :=
  within x (full p) || within x (other p) ||
    ((!x.testBit 0) && near x (full p) && near x (other p))

def allow (u : Node) (T S C : ℕ) (test testT : ℕ → Bool) :=
  let cnt := (u.extra.map Prod.snd).sum
  decide (u.t ≤ T ∧ u.s=S ∧ u.b=0 ∧ u.f=0) &&
    ((decide (cnt ≤ C) && u.extra.all (fun g => g.1.all test)) ||
     (decide (u.t+cnt ≤ T) && u.extra.all (fun g => g.1.all testT)))

def accept (p N s A B C : ℕ) (L R : Node) :=
  decide (3 ≤ p ∧ p+3 ≤ N ∧ A+B+2*C=s ∧ L.a=p ∧ R.a=N-p ∧ L.n=N-1 ∧ R.n=N-1 ∧
    min (Layered.fast N p) (s*(p*(N-p)+1)) ≤ L.weight+R.weight) &&
  allow L A B C (horizontal p) (fun x => near x (full p)) &&
  allow R B A C (fun x => vertical p (full (N-1) ^^^ x))
    (fun x => near (full (N-1) ^^^ x) (full (N-1) ^^^ full (N-p)))

end TR31.Opening
