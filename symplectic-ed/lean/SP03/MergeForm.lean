module
public import SP03.MergeSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.Ring

/-! The symbolic fraction calculation. The integer value records reduction at t = radix. Denominators remain units in the composite modulus. -/
@[expose] public section
namespace SP03.Merge
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000


open Polynomial
noncomputable section

abbrev R := ZMod md
def ev : ℤ[X] →+* R := eval₂RingHom (Int.castRingHom R) (radix : R)
@[simp] theorem ev_X : ev X = radix := by simp [ev]
@[simp] theorem ev_C (a : ℤ) : ev (C a) = a := by simp [ev]

/-- The fraction a/b, with a checked reduction at the radix. -/
structure Form where
  n : ℕ
  a : ℤ[X]
  b : ℤ[X]
  unit : IsUnit (ev b)
  realizes : ev a = (n : R) * ev b

namespace Form

def const (m : ℕ) : Form := ⟨m,C (m:ℤ),1,by simp,by simp⟩
instance (n : ℕ) : OfNat Form n := ⟨const n⟩

def plus (x y : Form) : Form :=
  ⟨x.n+y.n, x.a*y.b + x.b*y.a, x.b*y.b,
    by rw [map_mul]; exact x.unit.mul y.unit, by
      rw [map_add,map_mul,map_mul,map_mul,x.realizes,y.realizes,Nat.cast_add]; ring⟩

def times (x y : Form) : Form :=
  ⟨x.n*y.n, x.a*y.a, x.b*y.b,
    by rw [map_mul]; exact x.unit.mul y.unit, by
      rw [map_mul,map_mul,x.realizes,y.realizes,Nat.cast_mul]; ring⟩

instance : Add Form := ⟨plus⟩
instance : Mul Form := ⟨times⟩

def trim (x : Form) : Form :=
  ⟨x.n%md, x.a, x.b, x.unit, by rw [ZMod.natCast_mod]; exact x.realizes⟩

def tpow (k : ℕ) : Form :=
  ⟨radix^k,X^k,1,by simp,by simp⟩

def t : Form := ⟨radix,X,1,by simp,by simp⟩

theorem reduce {n : ℕ} (h : n%md=1) : (n : R) = 1 := by
  rw [← ZMod.natCast_mod n md,h,Nat.cast_one]

theorem cast_neg (n : ℕ) (u : n ≤ md) : ((md-n : ℕ) : R) = -(n:R) := by
  rw [Nat.cast_sub u,ZMod.natCast_self,zero_sub]

def unitFrac (n : ℕ) (f : ℤ[X]) (h : (n:R) * ev f = 1) : Form :=
  ⟨n, 1, f, isUnit_iff_exists_inv.mpr ⟨n, (mul_comm _ _).trans h⟩,by rw [map_one,h]⟩

theorem sc (w : ℤ) (h : w.natAbs ≤ 256) (e : w≠0) :
    (small w : R) * ev (C w) = 1 := by
  have a := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (units h)).1).1
  have u : (w.natAbs == 0)=false := by simp [e]
  simp only [u, Bool.false_or,Bool.and_eq_true, beq_iff_eq] at a
  rw [ev_C]
  rcases w.eq_nat_or_neg with ⟨n,rfl|rfl⟩
  · simpa using reduce a.1
  · have g := reduce a.2
    simp only [Int.natAbs_neg,Int.natAbs_natCast,Nat.cast_mul] at g h
    rw [cast_neg n (le_trans h (by decide : 256 ≤ md))] at g
    simpa using g

def invSmall (w : ℤ) : Form :=
  if h : w.natAbs ≤ 256 ∧ w ≠ 0 then unitFrac (small w) (C w) (sc w h.1 h.2)
  else const (small w)

theorem n_small (w : ℤ) : (invSmall w).n = small w := by
  unfold invSmall; split <;> rfl

theorem sc_ok {w : ℤ} (h : w.natAbs ≤ 256) (e : w ≠ 0) :
    (invSmall w).a = 1 ∧ (invSmall w).b = C w := by
  rw [invSmall,dite_eq_left ⟨h,e⟩]
  exact ⟨rfl,rfl⟩

end Form
end

end SP03.Merge
