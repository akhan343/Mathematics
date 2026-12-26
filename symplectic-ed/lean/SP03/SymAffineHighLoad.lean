module
public meta import Lean.Elab.Term

/-! Compact notation for certificate tables. A pair of base-32 digits
with ASCII offset 48, low digit first, is a ten-bit coefficient.
A high character in P..Z instead represents a run of 1 to 352 zeros.
The elaborator emits ordinary natural literals. All checks on those
literals run separately in the kernel. -/
public meta section
namespace SP03.SymAffine.High.Dense
open Lean Meta Elab Term

private def unpackText (width : Nat) (s : String) : TermElabM Nat := do
  let a := s.toUTF8
  unless a.size % 2 == 0 do throwError "odd length of a packed coefficient row"
  let mut w := 0
  for t in [:a.size/2] do
    let i := a.size-2-2*t
    let x := a[i]!.toNat
    let y := a[i+1]!.toNat
    unless 48 ≤ x && x < 80 && 48 ≤ y && y ≤ 90 do throwError "invalid coefficient digit"
    if y < 80 then
      w := (w <<< width) + ((y-48)*32+(x-48))
    else
      w := w <<< (width * ((y-80)*32 + (x-48) + 1))
  return w

elab "denseRows" width:num "[" ss:str,* "]" : term => do
  let width := width.getNat
  unless 10 ≤ width && width ≤ 64 do throwError "invalid coefficient width"
  let xs ← ss.getElems.mapM fun s => do
    return mkRawNatLit (← unpackText width s.getString)
  mkArrayLit (mkConst ``Nat) xs.toList

elab "denseWord" width:num s:str : term => do
  let width := width.getNat
  unless 10 ≤ width && width ≤ 64 do throwError "invalid coefficient width"
  return mkRawNatLit (← unpackText width s.getString)

end SP03.SymAffine.High.Dense
end
