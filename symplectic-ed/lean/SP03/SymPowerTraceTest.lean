module
public import SP03.SymPowerTraceData
public import SP03.SymPowerTraceSpread

/-! Arithmetic used to verify the trace matrices. The two quadratic
factors of the trace are stored as 528 rows of 64 entries. The common
right factor is transposed and repacked for a rectangular product. -/
@[expose] public section
namespace SP03.SymPower.Trace
open SymHidden SymBoundary
set_option maxHeartbeats 1500000

structure Frame where
  columns : Array ℕ
  rows : Array ℕ

def frameTest (u : Array ℕ) (f : Frame) (a : ℕ) :=
  all 8 fun k =>
    (row f.columns (8*a+k) == total 8 fun i =>
      get (row u a) i k * (1 <<< (28*(8*i)))) &&
    (row f.rows (8*a+k) == total 8 fun j =>
      get (row u a) k j * (1 <<< (28*(1*j))))

def ordered (f g : Frame) (a b : ℕ) :=
  total 8 fun k => row f.columns (8*a+k) * row g.rows (8*b+k)

def upper (f g : Frame) (i : ℕ) :=
  let a := row Tables.cols i / 32
  let b := row Tables.cols i % 32
  ordered f g a b + if a = b then 0 else ordered f g b a

def quad (p : Bool) (b c : Frame) (i : ℕ) :=
  if p then upper c b i + upper b c i else upper b b i

def leftTest (p : Bool) (b c : Frame) (u : Array ℕ) (i : ℕ) :=
  compare (quad p b c i) (row u i)

def rightTest (u v : Array ℕ) (s : ℕ) :=
  fits 528 (row v s) && all 528 fun i =>
    digit (row v s) i == read (row u i) (8*(s%8)+s/8)

def traceTest (p : Bool) (u v : Array ℕ) (i : ℕ) :=
  blocks (contract 64 (row u i) v) (row (table p) i)

end SP03.SymPower.Trace
end
