module
public import SP03.SymHiddenInput

/-! Small integer checker for the two leading quadratic systems. The
input matrix has 128 oriented equations, 32 trace multiples and the two
alternative extra traces. A row multiplier may use only its own trace. -/
@[expose] public section
namespace SP03.SymBoundary
open SymHidden

def frameTest (basis tr B C : Array ℕ) (a : ℕ) :=
  all 64 fun s =>
    let i := s/8
    let j := s%8
    let w := row basis a
    (read w s == digit (row Data.chartInv s) (32+a)) &&
    (read (row tr a) s == get w j i) &&
    (read (row B a) s == (total 8 fun t => get w i t * input j t) % 1009) &&
    (read (row C a) s == (total 8 fun t =>
      sign i (neg (sign t (get w (bar i) (bar t)))) * input j t) % 1009)

def term (basis tr B C : Array ℕ) (r a b : ℕ) : ℕ :=
  if r < 128 then
    let v := if r < 64 then basis else tr
    bilinear (row v a) (row v b) (r%64/8) (r%8)
  else if r < 160 then
    if r-128 = a then total 8 fun i => get (row B b) i i else 0
  else total 8 fun i => total 8 fun j =>
    get (row (if r=160 then B else C) a) i j * get (row B b) j i

def inputTest (basis tr B C columns G : Array ℕ) (r : ℕ) :=
  fits 528 (row G r) && all 528 fun i =>
    let w := row columns i
    let a := w/32
    let b := w%32
    let f := term basis tr B C r
    digit (row G r) i == (f a b + if a=b then 0 else f b a) % 1009

def shape (cols idx : Array ℕ) :=
  (all 528 fun u =>
    let w := row cols u
    decide (w / 32 ≤ w % 32) && (row idx w == u)) &&
  (all 1024 fun w =>
    if w/32 ≤ w%32 then
      decide (row idx w < 528) && (row cols (row idx w) == w)
    else true)

def reduceTest (extra : ℕ) (G mult rem : Array ℕ) (i : ℕ) :=
  let w := row mult i
  let p := contract 162 w G
  (read w extra == 0) && (all 128 fun j => digit p j % 1009 == if i=j then 1 else 0) &&
    all 400 fun j => digit p (128+j) % 1009 == read (row rem i) j

end SP03.SymBoundary
end
