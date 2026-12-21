module
public import SP03.FlowFreeLane

/-! Integer-only test for a scaled matrix and a simultaneous approximate right inverse. -/
@[expose] public section
noncomputable section
namespace SP03.FlowFree
open Matrix PrimeLift Triple.FourSplit.FlowOrbit
set_option maxHeartbeats 2500000

structure G (A : Type) where
  a : A
  b : A
  c : A
  d : A

variable {A : Type}
abbrev Gaussian := G ℕ
abbrev Tape := G Lane
abbrev Grid (A : Type) := Mat 4 (G A)

instance [Zero A] : Zero (G A) := ⟨⟨0,0,0,0⟩⟩
instance [Add A] : Add (G A) := ⟨fun u v => ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩⟩
instance : Neg (G A) := ⟨fun u => ⟨u.b,u.a,u.d,u.c⟩⟩
instance [Add A] : Sub (G A) := ⟨fun u v => u + (-v)⟩

def mix [Add A] [SMul ℕ A] (x : Gaussian) (y : G A) : G A :=
  ⟨x.a • y.a + x.b • y.b + x.c • y.d + x.d • y.c,
   x.a • y.b + x.b • y.a + x.c • y.c + x.d • y.d,
   x.a • y.c + x.b • y.d + x.c • y.a + x.d • y.b,
   x.a • y.d + x.b • y.c + x.c • y.b + x.d • y.a⟩

def prod [Add A] [SMul ℕ A] (X : Grid ℕ) (H : Grid A) : Grid A :=
  of fun i j =>
    (mix (X i (.inl 0)) (H (.inl 0) j) + mix (X i (.inl 1)) (H (.inl 1) j) +
     mix (X i (.inl 2)) (H (.inl 2) j) + mix (X i (.inl 3)) (H (.inl 3) j)) +
    (mix (X i (.inr 0)) (H (.inr 0) j) + mix (X i (.inr 1)) (H (.inr 1) j) +
     mix (X i (.inr 2)) (H (.inr 2) j) + mix (X i (.inr 3)) (H (.inr 3) j))

def right (X : Grid A) : Grid A :=
  of fun i => Sum.elim (fun j => -X i (.inr j)) (fun j => X i (.inl j))

def pos (i j : Ix) := 8*idx i+idx j
def raw (x : ℕ) (i j : Ix) (r : ℕ) := x >>> (155*(2*pos i j+r)) % 2^155
def center (x : ℕ) : Grid ℕ :=
  of fun i j => ⟨raw x i j 0,2^154,raw x i j 1,2^154⟩
def datumC (x : ℕ) : Grid ℕ := diagonal (fun i => center x i i)

def columns (u : Array ℕ) : Grid Lane :=
  of fun i j => ⟨load (u[2*pos i j]?.getD 0),repeatN (2^55),
    load (u[2*pos i j+1]?.getD 0),repeatN (2^55)⟩

def lhs (D X : Grid ℕ) : Grid ℕ :=
  let R := right (prod (D-X)ᵀ X)
  prod (right Xᵀ) X - right (diagonal fun _ => ⟨2^288,0,0,0⟩) + (R + Rᵀ)

def applyJac (D X : Grid ℕ) (H : Grid Lane) : Grid Lane :=
  let A := prod (right Xᵀ) H
  let B := right (prod (D-X)ᵀ H) - right (prod Xᵀ H)ᵀ
  A - Aᵀ + (B + Bᵀ)

def identityCols : Grid Lane := of fun i j => ⟨flag (pos i j) (2^176),0,0,0⟩

def small (x : Gaussian) : Bool :=
  decide (x.a ≤ x.b+2^177) && decide (x.b ≤ x.a+2^177) &&
  decide (x.c ≤ x.d+2^177) && decide (x.d ≤ x.c+2^177)
def tiny (x : Tape) : Bool := bounded x.a x.b (2^165) && bounded x.c x.d (2^165)

def verify (d x : ℕ) (u : Array ℕ) : Bool :=
  let R := lhs (datumC d) (center x)
  let E := applyJac (datumC d) (center x) (columns u) - identityCols
  (all fun i => all fun j => small (R i j)) &&
    (all fun i => all fun j => tiny (E i j))

end SP03.FlowFree
end
