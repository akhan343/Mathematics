module
public import TR31.NodePromoteCheck
public import TR31.NodeCheck

/-! Arithmetic for an unbranched sequence of cuts in degree four. The
checker uses group dimensions and multiplicities only. -/

@[expose] public section
namespace TR31.FourBlock

structure State where
  n : ℕ
  A : ℕ
  B : ℕ
  f : ℕ
  h : ℕ
  deriving Repr, DecidableEq

abbrev Cut := ℕ × ℕ × ℕ

def Y : List ℕ := [7,11,13,14,19,35,49,50]
def X6 : List ℕ := [15,23,27,29,30,39,43,45,46,51,53,54,57,58]

def X (n : ℕ) : List ℕ :=
  X6 ++ (List.range (n-6)).flatMap fun j => Y.map fun x => 2^(6+j) + x

def L (s : State) : Node :=
  ⟨4,s.n,s.A,s.B,0,s.f,Node.addRun [] (X s.n) s.h⟩

def R (n y w b z t h : ℕ) : Node :=
  ⟨3,n,y,w,b,z,Node.addRun (Node.addRun [] Y h) (Node.pair 3 n) t⟩

def next (s : State) (c : Cut) : State :=
  ⟨s.n-1,s.A-c.1,s.B-c.2.1+c.1,c.2.2,s.h⟩

def tail (s : State) (cs : List Cut) : State := cs.foldl next s

abbrev Sizes := List (ℕ × ℕ)
def item (d a : ℕ) : Sizes := if a = 0 then [] else [(d,a)]

def ls (s : State) : Sizes :=
  [(4*(s.n-4)+1,s.A),(s.n-4+1,s.B),(5,0),(1,s.f)] ++ item (14+(s.n-6)*8) s.h

def rs (n y w b z t h : ℕ) : Sizes :=
  [(3*(n-3)+1,y),(n-3+1,w),(4,b),(1,z)] ++ (item 8 h ++ item (1+(n-3)*2) t)

def weight (l : Sizes) := (l.map (fun (d,k) => d*k)).sum

def threshold (p n : ℕ) (l : Sizes) : Bool :=
  let M := Layered.fast n p
  let D := l.foldr (fun (d,k) z => if k = 0 then z else max d z) 0
  decide (weight l ≤ M) && l.all fun (d,k) =>
    let w := (l.map (fun (m,j) => (if d ≤ m then m else 0)*j)).sum
    k == 0 || decide (w ≤ d ∨ w-d+(d-1)*D < M)

def promote (p n k : ℕ) (l : Sizes) : Bool :=
  let M := Layered.fast n p
  let a := (l.map fun z => (if k < z.1 then 1 else 0)*z.2).sum
  let D := (l.map fun z => if z.2 = 0 then 0 else z.1).foldr max 0
  decide (a * (p*(n-p)+1) ≤ M) &&
    l.all fun z =>
      let w := (l.map fun v => (if z.1 ≤ v.1 then v.1 else 0)*v.2).sum
      decide (z.2 = 0 ∨ k < z.1 ∨ w ≤ z.1 ∨ w-z.1+(z.1-1)*D < M)

def lCheck (s : State) : Bool :=
  decide (12 ≤ s.n) &&
    ((s.h == 0 && promote 4 s.n 1 (ls s)) || threshold 4 s.n (ls s))

def rCheck (n y w b z t h : ℕ) : Bool :=
  let l := rs n y w b z t h
  decide (12 ≤ n) && (promote 3 n (if h = 0 then 4 else 8) l || threshold 3 n l)

def rightSizes (s : State) (c : Cut) : Sizes :=
  rs (s.n-1) c.1 (c.2.1-2*c.2.2) (s.A-c.1) (s.B-c.2.1) c.2.2 s.h

def stepCheck (s : State) (c : Cut) : Bool :=
  decide (13 ≤ s.n ∧ c.1 ≤ s.A ∧ c.2.1 ≤ s.B ∧ 2*c.2.2 ≤ c.2.1 ∧
    weight (ls s) ≤ Layered.fast s.n 4 ∧
    weight (ls (next s c)) + weight (rightSizes s c) + s.f = weight (ls s)) &&
  rCheck (s.n-1) c.1 (c.2.1-2*c.2.2) (s.A-c.1) (s.B-c.2.1) c.2.2 s.h

def runCheck : State → List Cut → Bool
  | _, [] => true
  | s, c::cs => stepCheck s c && runCheck (next s c) cs

lemma tail_le (s : State) (cs : List Cut) : (tail s cs).n ≤ s.n := by
  induction cs generalizing s with
  | nil => exact le_rfl
  | cons c cs ih => exact (ih (next s c)).trans (Nat.sub_le _ _)

end TR31.FourBlock
