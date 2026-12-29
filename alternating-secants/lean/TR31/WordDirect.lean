module
public import TR31.WordCubic

/-!
# Reducing wrapper overhead in the sparse cubic check

These definitions spell out primitive operations on natural numbers.
All checks are kernel reductions, linked to the ordinary statement by
the theorem below.
-/
@[expose] public section
namespace TR31.Word.Direct
open TR31.Small
def digit (x i : Nat) := Nat.mod (Nat.shiftRight x (Nat.mul 8 i)) 256
def minor (d : T) (n a b j : Nat) : Nat :=
  let z := digit d.cols (Nat.mul 3 j)
  let l := Nat.mod (digit d.cols (Nat.add (Nat.mul 3 j) 2)) 3
  let v := Nat.mod (Nat.add l 1) 3
  let w := Nat.mod (Nat.add l 2) 3
  let x := Nat.mul (Nat.add (Nat.mul z n) a) 3
  let y := Nat.mul (Nat.add (Nat.mul z n) b) 3
  let f := digit d.frames
  Nat.mod (Nat.sub (Nat.add (Nat.mul (f (Nat.add x v)) (f (Nat.add y w))) 16449536)
    (Nat.mul (f (Nat.add x w)) (f (Nat.add y v)))) 251

def start (d : T) (e : Nat) := Nat.mod (Nat.shiftRight d.offsets (Nat.mul 16 e)) 65536

def sumD (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => Nat.add (sumD f k) (f k)

def part (d : T) (n e a b : Nat) :=
  let o := start d e
  sumD (fun i => Nat.mul (minor d n a b (Nat.add o i)) (d.V (Nat.add o i)))
    (Nat.sub (start d (Nat.add e 1)) o)

def lhs (d : T) (n i : Nat) :=
  let x := digit d.rows (Nat.mul 3 i)
  let y := digit d.rows (Nat.add (Nat.mul 3 i) 1)
  let z := digit d.rows (Nat.add (Nat.mul 3 i) 2)
  Nat.add (Nat.add (part d n x y z) (part d n y z x)) (part d n z x y)

def test (d : T) (n m : Nat) : Bool :=
  allN (fun i => Nat.beq (lhs d n i) (Nat.add (Nat.pow 2 (Nat.mul 32 i))
    (Nat.mul 251 (d.Q i)))) m

theorem sumD_eq (f : ℕ → ℕ) (n : ℕ) : sumD f n = sumN f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumD,sumN,ih]; rfl

theorem part_eq (d : T) (n e a b : ℕ) : part d n e a b = Word.part d n e a b := by
  simp only [part,sumD_eq]
  rfl

theorem lhs_eq (d : T) (n i : ℕ) : lhs d n i = Word.lhs d n i := by
  simp only [lhs,part_eq]
  rfl

theorem correct (d : T) (n m : ℕ) : test d n m = Word.test d n m := by
  simp only [test,lhs_eq]
  rfl

end TR31.Word.Direct
