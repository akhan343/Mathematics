import Transfer.Sum
/-! End-to-end tests, separate from all correctness theorems. -/
namespace MF25.QE.Examples

def x : E (Fin 2) := .var 0
def y : E (Fin 2) := .var 1
def zero {σ : Type} (p : E σ) : Tree σ Bool := .branch p (fun s => .leaf (s == 0))
def image (p : E (Fin 2)) : Tree (Fin 1) Bool :=
  engine.project ((zero p).reindex (Fin.cases none some))

-- Punctured line, closed half line, empty set and full line.
#guard !anyPoint (image (x*y-1)).hole
#guard !(image (x*y-1)).run (fun _ => 0)
#guard (image (x*y-1)).run (fun _ => -1)
#guard anyPoint (image (x*x-y)).hole
#guard !(image (x*x-y)).run (fun _ => -1)
#guard (image (x*x-y)).run (fun _ => 0)
#guard !anyPoint (image (x*x+y*y+1))
#guard !anyPoint (image (x*x-y*y)).hole

-- A formally nontrivial branch test that is identically zero.
#guard !anyPoint (zero (x*y - y*x)).hole
#guard anyPoint (zero (x*y)).hole

-- Universal gate equations. No table of answers is used.
#guard covers 0 0
#guard covers 0 1
#guard !covers 0 2
#guard covers 1 0
#guard covers 1 1
#guard covers 1 2
#guard !covers 1 3
#guard !covers 2 5
#guard formula 0 == 1
#guard formula 1 == 2
#guard Compact.check 2 3
#guard Compact.check 2 4
#guard Compact.compute 2 == 4
#guard sumFormula 0 == 1
#guard sumFormula 1 == 2
#eval [formula 0, formula 1, Compact.compute 2]
end MF25.QE.Examples
