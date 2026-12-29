module
public import TR31.WordDirect
meta import Lean.Elab.Term

/-!
# Compressed input for sparse right-inverse proofs

The elaborator emits only a data term. The quotient words are proposals,
checked by the same kernel proofs as manually supplied data. None of
the computations below creates a proof term.
-/

public meta section
namespace TR31.Word.Encoding
open Lean

private def spread (m x : Nat) : Nat := Id.run do
  let mut value := 0
  for i in [:m] do
    value := value ||| (((x >>> (8*i)) &&& 255) <<< (32*i))
  return value

private partial def branch (a : Array Nat) (lo hi : Nat) : Expr :=
  if lo+1 >= hi then mkRawNatLit a[lo]! else
    let mid := (lo+hi)/2
    let h := mkApp2 (mkConst ``Nat.ble) (mkBVar 0) (mkRawNatLit (mid-1))
    mkApp4 (mkConst ``cond [Level.one]) (mkConst ``Nat) h
      (branch a lo mid) (branch a mid hi)

private def lookup (a : Array Nat) : Expr :=
  mkLambda `i .default (mkConst ``Nat) (branch a 0 a.size)

private def propose (n fr rs cs os : Nat) (v : Array Nat) (i : Nat) : Nat := Id.run do
  let get := fun x j : Nat => (x >>> (8*j)) % 256
  let bound := fun e : Nat => (os >>> (16*e)) % 65536
  let mut total := 0
  for l in [:3] do
    let e := get rs (3*i+l)
    let a := get rs (3*i+(l+1)%3)
    let b := get rs (3*i+(l+2)%3)
    for j in [bound e:bound (e+1)] do
      let z := get cs (3*j)
      let t := get cs (3*j+2)
      let x := (z*n+a)*3
      let y := (z*n+b)*3
      let u := (t+1)%3
      let w := (t+2)%3
      let k := (get fr (x+u)*get fr (y+w) + 65536*251 - get fr (x+w)*get fr (y+u))%251
      total := total + k*v[j]?.getD 0
  return (total - 2^(32*i))/251

elab "wordData% " n:num fr:num rs:num cs:num os:num "[" vs:num,* "]" : term => do
  let m := vs.getElems.size
  if m == 0 then throwError "a nonempty proposed inverse is required"
  let v := vs.getElems.map fun b => spread m b.getNat
  let q := (Array.range m).map (propose n.getNat fr.getNat rs.getNat cs.getNat os.getNat v)
  return mkApp6 (mkConst ``T.mk) (mkRawNatLit fr.getNat) (mkRawNatLit rs.getNat)
    (mkRawNatLit cs.getNat) (mkRawNatLit os.getNat) (lookup v) (lookup q)

end TR31.Word.Encoding
