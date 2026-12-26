module
public meta import Lean.Elab.Term

/-! Packed inputs for the free-orbit and dyadic certificates.

Each string contains whole words in big-endian order, using the standard
Base64 alphabet without padding. Only the notation is new. It expands to
literal naturals before the existing kernel checks run. -/
public meta section
namespace SP03.PackedNats
open Lean Meta Elab Term

private def digit (c : Nat) : TermElabM Nat := do
  if 65 ≤ c && c ≤ 90 then return c - 65
  if 97 ≤ c && c ≤ 122 then return c - 97 + 26
  if 48 ≤ c && c ≤ 57 then return c - 48 + 52
  if c == 43 then return 62
  if c == 47 then return 63
  throwError "invalid Base64 digit in certificate"

private def words (ss : Array StrLit) (lanes digits width offset : Nat) :
    TermElabM (List Expr) := do
  let mut result := #[]
  for s in ss do
    let a := s.getString.toUTF8
    let len := lanes * digits
    unless a.size > 0 && a.size % len == 0 do
      throwErrorAt s "incomplete certificate word"
    for i in [:a.size / len] do
      let mut w := 0
      for j in [:lanes] do
        let mut v := 0
        let start := i * len + j * digits
        for k in [:digits] do
          v := (v <<< 6) + (← digit a[start+k]!.toNat)
        w := (w <<< width) + (v + offset)
      result := result.push (mkRawNatLit w)
  return result.toList

-- Each signed inverse entry fits in 48 bits. Restore the original
-- 56-bit bias and stride of the 64 lanes in each packed vector.
elab "inverseRows" "[" ss:str,* "]" : term => do
  let xs ← words ss.getElems 64 8 56 (2^55 - 2^47)
  unless xs.length == 128 do throwError "expected 128 inverse vectors"
  mkArrayLit (mkConst ``Nat) xs

-- 666 bits of scalar bounds, left-padded to 84 bytes.
elab "dyadicRows" "[" ss:str,* "]" : term => do
  let xs ← words ss.getElems 1 112 672 0
  unless 0 < xs.length && xs.length ≤ 128 do throwError "expected 1 to 128 dyadic records"
  mkListLit (mkConst ``Nat) xs

end SP03.PackedNats
end
