module
public import SP03.SymAffineHighEval
public import SP03.SymAffineNextFullCore

/-! A row is either one of the 524 solved products, one of the 1854
retained products, or is determined by a lower-order commutation.
The dense coefficient vectors are checked against the transposed
solutions or against a product of two previously checked tables. -/
@[expose] public section
namespace SP03.SymAffine.High.Quartic
open _root_.SP03.SymAffine.High.Dense SymmetricCut.Compressed
open Next.Full (n p N Keys order)
open SymHidden (row all digit)

abbrev Actions := ℕ → Array ℕ
def name (i : ℕ) : Fin 11 := ⟨i%11,by omega⟩

def test (pivs out : Keys) (B : Actions) (code : ℕ) (i j : ℕ) :=
  let t := (code >>> (16*j)) % 65536
  let z := row (B i) j
  if t < N then
    order (Marked.anchor (name i) :: Third.kept j) == decode 4 (pivs t) &&
    if t < n then all 1854 (fun r => lane z r == digit (out r) t)
    else decide (p ≤ t) && (z == unit (t-p))
  else
    let d := (t-N)/433
    let l := (t-N)%433
    let v := row (B i) l
    decide (j < 379 ∧ d < i ∧ 379 ≤ l) &&
    (Third.kept j == Marked.anchor (name d) :: Third.kept l) &&
    (part 0 1421 v == 0) &&
    (z == product 1854 (part 1421 433 v) (B d).toList)

end SP03.SymAffine.High.Quartic
end
