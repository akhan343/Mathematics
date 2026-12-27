import RA18.SphereScript

/-!
Command-line decoder of per-root byte streams. This module is optional.
The proof of soundness in SphereScript accepts an arbitrary Page.
A parser bug may give the wrong page, but does not affect that theorem.
Running compiled code is separate from reducing a term in the kernel.

Usage from the repository root after lake build RA18.SphereScript

    lake env lean --run gtz-selection/lean/RA18/SphereReplay.lean DIR i j k [i j k ...]
-/
namespace RA18.Sphere.Fixed.Decoder
set_option linter.style.longLine false

structure Cursor where
  bytes : ByteArray
  pos : Nat

abbrev ReadM := StateT Cursor (Except String)

def byte : ReadM Nat := do
  let r ← get
  if hp : r.pos < r.bytes.size then
    set {r with pos := r.pos+1}
    return r.bytes[r.pos].toNat
  throw s!"truncated proof at byte {r.pos}"

def tag : ReadM Char := do
  return Char.ofNat (← byte)

def number (bits : Nat) : ReadM Int := do
  let n := (← byte) + (← byte)*256 + (← byte)*65536 + (← byte)*16777216
  let m : Int := if 2147483648 ≤ n then (n:Int) - 4294967296 else n
  return m * 2^(44-bits)

def choice : Char → ReadM Choice
  | 'E' => pure .empty
  | 'C' => do
    let a ← number 28
    let b ← number 28
    let c ← number 28
    let d ← number 28
    let e ← number 28
    let f ← number 28
    let u ← number 26
    return .dual ⟨![a,b,c,d,e,f],u⟩
  | x => throw s!"invalid linear choice {x}"

def vector : ReadM IP := do
  let a ← number 26
  let b ← number 26
  let c ← number 26
  return ![a,b,c]

def readWork : Nat → ReadM (Work × Nat)
  | 0 => throw "triangle too deep"
  | n+1 => do
    match ← tag with
    | 'R' => return (.defer,1)
    | 'X' => return (.leaf .drop,0)
    | 'S' =>
      let (a,i) ← readWork n
      let (b,j) ← readWork n
      let (c,k) ← readWork n
      let (d,l) ← readWork n
      return (.split ![a,b,c,d],i+j+k+l)
    | 'P' =>
      let l ← vector
      let m ← vector
      let s ← number 26
      let t ← number 26
      let a ← choice (← tag)
      let b ← choice (← tag)
      return (.leaf (.joint ⟨l,m,s,t⟩ a b),0)
    | c => return (.leaf (.direct (← choice c)),0)

def readPage : Nat → Nat → ReadM Page
  | 0,_ => throw "box too deep"
  | n+1,len => do
    match ← tag with
    | 'X' => return .drop
    | 'N' =>
      let mut u := []
      let mut k := 0
      for _ in [:len] do
        let (w,i) ← readWork 24
        u := w::u
        k := k+i
      if k=0 then return .last u.reverse
      let a ← readPage n k
      let b ← readPage n k
      let c ← readPage n k
      let d ← readPage n k
      let e ← readPage n k
      let f ← readPage n k
      let g ← readPage n k
      let h ← readPage n k
      return .descend u.reverse fun x y z =>
        if x then
          if y then (if z then h else g) else (if z then f else e)
        else
          if y then (if z then d else c) else (if z then b else a)
    | c => return .base (← choice c)

def parse (bytes : ByteArray) : Except String Page := do
  let (p,c) ← (readPage 23 64).run ⟨bytes,0⟩
  if c.pos = bytes.size then return p
  throw s!"unused bytes at position {c.pos}"

def coordinate (s : String) : IO Int := do
  match s.toInt? with
  | none => throw (IO.userError "expected integer coordinate")
  | some i => return i

def run (dir : String) : List String → IO Unit
  | [] => pure ()
  | x::y::z::xs => do
    let i ← coordinate x
    let j ← coordinate y
    let k ← coordinate z
    unless 10 ≤ i && i ≤ 23 && 0 ≤ j && j ≤ i && -j-1 ≤ k && k ≤ j do
      throw (IO.userError "not a root")
    let fn := s!"{dir}/{i}-{j}-{k}.bin"
    let bytes ← IO.FS.readBinFile fn
    match parse bytes with
    | .error e => throw (IO.userError s!"{fn} {e}")
    | .ok p =>
      unless checkRoot i j k p do throw (IO.userError s!"{fn} did not pass")
      IO.println s!"accepted {i} {j} {k}"
    run dir xs
  | _ => throw (IO.userError "expected triples")

end RA18.Sphere.Fixed.Decoder

def main (xs : List String) : IO Unit := do
  match xs with
  | dir::x::rest => RA18.Sphere.Fixed.Decoder.run dir (x::rest)
  | _ => throw (IO.userError "expected DIR i j k [i j k ...]")

