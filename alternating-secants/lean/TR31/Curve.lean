module

public import TR31.CubeCell
public import TR31.CubeAnchor

/-! Quadratic progressions of single-cut cubic interpolation tests. -/
@[expose] public section
namespace TR31.CubeAnchor

structure Curve where
  m : ℕ
  x : ℕ
  y : ℕ
  a : ℕ
  b : ℕ
  u : ℕ
  da : ℕ
  du : ℕ
  ax : ℕ
  ay : ℕ
deriving DecidableEq, Repr

namespace Curve

def H (k : ℕ) := 81*k
def dx (k : ℕ) := 3*k*(3*k-2)
def dy (k : ℕ) := 9*k
def d2a (k : ℕ) := 729*k*k
def d2u (k : ℕ) := k*H k*H k

def M (p : Curve) (k t : ℕ) := p.m + t*H k
def X (p : Curve) (_k t : ℕ) := p.x + t*p.ax
def Y (p : Curve) (_k t : ℕ) := p.y + t*p.ay
def A (p : Curve) (k t : ℕ) := p.a + t*p.da + t.choose 2*d2a k
def U (p : Curve) (k t : ℕ) := p.u + t*p.du + t.choose 2*d2u k

def Holds (p : Curve) (k t : ℕ) : Prop :=
  W (Cell.cuts k 0 0) 1 (k + p.M k t)
    (Cell.counts (p.X k t) (p.Y k t) (p.A k t) p.b 0 0 0 0 0) (p.U k t)

def next (p : Curve) (k : ℕ) : Curve :=
  ⟨p.m+H k,p.x+p.ax,p.y+p.ay,p.a+p.da,p.b,p.u+p.du,p.da+d2a k,p.du+d2u k,p.ax,p.ay⟩

theorem next_holds (p : Curve) (k t : ℕ) : (p.next k).Holds k t ↔ p.Holds k (t+1) := by
  simp only [Holds,M,X,Y,A,U,next,Nat.choose_succ_succ,Nat.choose_one_right]
  ring_nf

end Curve
end TR31.CubeAnchor
