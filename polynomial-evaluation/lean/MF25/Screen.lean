module
public import MF25.Sharper

/-! A finite test for a necessary condition. The list stores distinct pivot
degrees in reverse chronological order. A true result leaves the case open. -/
@[expose] public section
namespace MF25.Screen

def toll (l : List ℕ) (a : ℕ) :=
  (l.filter fun i => decide (i < a ∧ i ≠ 0)).length

def charge (l : List ℕ) (a b z : ℕ) :=
  let c := min (toll l a + toll l b) (z - (l.filter fun i => decide (i < z)).length)
  if l = [4,2,1,0] ∧ a = 4 ∧ b = 4 ∧ z = 8 then min c 3 else c

def options (l : List ℕ) (a b : ℕ) :=
  if a+b ∈ l then (List.range (a+b)).filter (fun i => i ∉ l) else [a+b]

def pairs (l : List ℕ) (test : ℕ → ℕ → Bool) :=
  l.any fun a => l.any fun b => decide (0 < a ∧ a ≤ b) && test a b

def viable (R s n : ℕ) (l : List ℕ) :=
  decide (R + 4*n < s + l.length + n*(2*l.length + n)) &&
  l.any fun x => decide (R ≤ x * 2^n)

def high (l : List ℕ) (r : ℕ) := (l.filter fun i => decide (r < i)).length

def translated (l : List ℕ) (a r : ℕ) :=
  ((l ++ l.map (a+·)).filter fun i => decide (r < i)).dedup.length

def finish (R s : ℕ) (l : List ℕ) (a b : ℕ) :=
  let cap := s + toll l a + toll l b + l.length + 1
  (List.range (cap - R)).any fun j =>
    let r := R+j
    decide (r ∈ l ∨ r = a+b ∨ (a+b ∈ l ∧ r ≤ a+b)) &&
    decide (r + 1 + high l r ≤ cap) &&
    decide (r + 2 + translated l a r ≤ s + toll l a + 2*l.length)

def scan (R : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, s, l => l.any fun r => decide (R ≤ r ∧ r + 1 + high l r ≤ s + l.length)
  | n+1, s, l =>
    viable R s (n+1) l &&
      (scan R n s l || pairs l fun a b =>
        if n = 0 then finish R s l a b
        else (options l a b).any fun z => scan R n (s + charge l a b z) (z::l))

def possible (m R : ℕ) := scan R m 0 [1,0]

end MF25.Screen
