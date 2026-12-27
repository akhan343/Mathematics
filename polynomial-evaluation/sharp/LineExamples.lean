import Transfer.Line
import Transfer.Sturm
import Transfer.Eliminate

/-!
Closed executable checks for the one-variable elimination step.

Run with `lake env lean LineExamples.lean`. These examples are regression
tests. No proof in Transfer depends on their evaluation.
-/
namespace MF25.QE.LineExamples
def X : U Empty := .X

def sat {n : ℕ} (Q : Fin n → U Empty) (t : Fin n → SignType) : Bool :=
  Tree.run Empty.elim (line query Q (fun s => decide (s = t)))

-- Empty conjunction and constant factors, including everything identically zero.
#guard sat (n := 0) Fin.elim0 Fin.elim0
#guard sat ![0, 0, -1] ![0, 0, -1]
#guard !sat ![0, 0, -1] ![0, 1, -1]

-- Quadratic discriminants of all signs and both signs of the leading term.
#guard !sat ![X*X + 1] ![0]
#guard sat ![X*X - 1] ![0]
#guard sat ![-(X*X)] ![0]
#guard !sat ![-(X*X) - 1] ![1]
#guard sat ![-(X*X) + 1] ![1]

-- Forced linear substitution into a nonlinear predicate.
#guard sat ![X - 1, X*X+1] ![0, 1]
#guard !sat ![X - 1, X*X+1] ![0, 0]
#guard sat ![0, 1, X - 1, X*X+1] ![0, 1, 0, 1]
#guard !sat ![0, 1, X - 1, X*X+1] ![1, 1, 0, 1]
#guard sat ![-X-X + 1, X*X*X] ![0, 1]

-- Affine intervals and points, with coincident roots and negative slopes.
#guard sat ![X] ![0]
#guard sat ![X - 1, X, -X-1] ![-1, 1, -1]
#guard !sat ![X - 1, X, -X-1] ![-1, 1, 1]
#guard sat ![X - 1, X, -X-1] ![-1, 0, -1]
#guard !sat ![X - 1, X, -X-1] ![-1, 0, 0]
#guard sat ![X - 1, 1 - X] ![0, 0]
#guard !sat ![X - 1, 1 - X] ![0, 1]

-- Whole-line tails and a cubic equation using the symbolic Sturm query.
#guard sat ![X*X*X + 1] ![-1]
#guard sat ![X*X*X + 1] ![0]

-- The query moments (2,0,2) represent opposite nonzero signs at two roots.
def moments (e : Fin 1 → Fin 3) : ℤ := if e 0 == 1 then 0 else 2
#guard Line.anyRoot (fun s => s 0 == .pos) moments
#guard !Line.anyRoot (fun s => s 0 == .zero) moments
#guard Line.anyRoot (fun s => s 0 == .neg) moments
end MF25.QE.LineExamples
