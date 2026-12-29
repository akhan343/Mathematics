module
public import TR31.BinarySound
meta import Lean.Elab.Term


/-! Compressed data for binary orbit tests. The elaborator only proposes
numerical input to the checker. It does not supply any proof terms. -/

@[expose] public def TR31.Direct.chooseBelow (k : Nat) (left right : Nat → Nat) (i : Nat) : Nat :=
  bif Nat.ble i k then left i else right i

public meta section
namespace TR31.Direct.Encoding
open Lean

private def unpack (n x : Nat) : Array Nat := Id.run do
  let mut xs := #[]
  let mut t := x
  for _ in [:x.log2+1] do
    if t == 0 then break
    xs := xs.push (t % (1 <<< n))
    t := t >>> n
  return xs

private partial def branch (ks vals : Array Nat) (lo hi : Nat) : Expr :=
  if lo+1 >= hi then mkLambda `_ .default (mkConst ``Nat) (mkRawNatLit vals[lo]!) else
    let mid := (lo+hi)/2
    mkApp3 (mkConst ``TR31.Direct.chooseBelow) (mkRawNatLit ks[mid-1]!)
      (branch ks vals lo mid) (branch ks vals mid hi)

private def lookup (ks vals : Array Nat) : Expr := branch ks vals 0 ks.size

private def masks : Nat → Nat → List Nat
  | 0, _ => [0]
  | p+1, n => (List.range n).flatMap fun j =>
    (masks p j).map fun a => (1 <<< j) + a

private def column (index : Std.HashMap Nat Nat) (g : Nat) : Nat → Nat → Nat → Nat
  | 0, _, y => 1 <<< index.getD y 0
  | p+1, a, y =>
    let i := a.log2
    let d := g >>> (24*i)
    let use := fun z =>
      let j := z % 256
      let b := 1 <<< (j-1)
      if j == 0 || y &&& b != 0 then 0 else column index g p (a % (1 <<< i)) (y ||| b)
    use d ^^^ use (d >>> 8) ^^^ use (d >>> 16)

private def propose (p n : Nat) (groups : Array (Array Nat)) (gs : Array Nat) : Option Expr :=
  Id.run do
    let ks := (masks p n).toArray
    let mut index : Std.HashMap Nat Nat := {}
    for k in ks, i in [:ks.size] do
      index := index.insert k i
    let m := groups.foldl (fun s xs => s + xs.size) 0
    let mut piv := Array.replicate ks.size 0
    let mut r := 0
    for xs in groups, g in gs do
      for a in xs do
        let v := column index g p a 0
        let mut x := (v <<< m) + (1 <<< r)
        r := r+1
        for _ in [:ks.size+1] do
          let k := x.log2
          if k < m then return none
          let t := piv[k-m]!
          if t == 0 then
            piv := piv.set! (k-m) x
            break
          x := x ^^^ t
    let mut vals := #[]
    for x in piv, k in [:ks.size] do
      let mut y := x % (1 <<< m)
      let mut z := (x >>> m) % (1 <<< k)
      for _ in [:k] do
        if z == 0 then break
        let j := z.log2
        y := y ^^^ vals[j]!
        z := z ^^^ (1 <<< j)
      vals := vals.push y
    return some (lookup ks vals)

elab "directMaps% " "[" xs:num,* "]" : term => do
  let gs := xs.getElems.map fun x => x.getNat
  if gs.isEmpty then throwError "no proposed matrices"
  return lookup (Array.range gs.size) gs

elab "directInverse% " p:num n:num t:num x:num "[" gs:num,* "]" : term => do
  let g := gs.getElems.map fun x => x.getNat
  let groups := (Array.replicate (g.size-1) (unpack n.getNat t.getNat)).push (unpack n.getNat x.getNat)
  let some result := propose p.getNat n.getNat groups g
    | throwError "binary search proposal failed"
  return result

end TR31.Direct.Encoding
