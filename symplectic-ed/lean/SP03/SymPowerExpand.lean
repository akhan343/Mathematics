module
public import SP03.SymPowerCost
public import SP03.SymPowerMonomial
public import SP03.SymFlagZero

/-! Read the simultaneous quartic reductions as scalar identities at a
point of the homogeneous equations. First reinsert the omitted zero
coefficients and apply the 128 verified quadratic equations. -/
@[expose] public section
noncomputable section
namespace SP03.SymPower
open SymHidden
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
open SymBoundary SymBoundary.Tail MvPolynomial
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps

variable {K : Type} [Field K] (v : R →+* K)

def point (i : Letter) := v (X i)
def quad (j : ℕ) := val (point v) (pairMark (row Tables.cols j))

theorem quad_ok (i : Col) : quad v i.val = v (mon Tables.cols i) := by
  rw [quad,val_pair,mon,map_mul]
  rfl

theorem cast (n : ℕ) : v (C (n : F)) = (n : K) := by
  rw [map_natCast,map_natCast]

include v in
theorem char : (1009 : K) = 0 := by
  have a := cast v 1009
  rw [Nat.cast_ofNat,Nat.cast_ofNat,show (1009 : F) = 0 by decide,map_zero,map_zero] at a
  exact a.symm

theorem pivot_zero {p : Bool} (van : ∀ i, v (Macaulay.generator Marked.chart p i) = 0)
    {l : Letter} (nz : v (X l) ≠ 0) (r : Fin 128) :
    ∑ j : Col, (SymFourth.rawCoeff p r.val j.val : K) * quad v j.val = 0 := by
  have a := SymFlag.valid_zero v van nz (by decide) (SymFourth.pivot_mem p r)
  simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul,cast, SymFourth.atom] at a
  simp only [quad_ok]
  exact a

def mass (t : Chart) (p : Bool) (d : Data) (w : Fin lanes) (i j : ℕ) : K :=
  ∑ r : Fin (t.len (t.grade i)), (SymFourth.rawCoeff p (t.pivot (t.grade i) r.val) j : K) *
    digit (Bank.fetch d.weights (d.off i+r.val)) w.val

def expanded (t : Chart) (p : Bool) (d : Data) (w : Fin lanes) (i j : ℕ) : K :=
  quad v i * quad v j * (mass t p d w i j +
    (read (d.trace i) j : K) * digit d.extra w.val)

namespace Checked
variable {t : Chart} {u : Index} {d : Data} {m : Shift.Maps} {p : Bool}
    (h : Form t u) (e : Checked t u p d m)
include h e

theorem pair_eq (w : Fin lanes) (i : Col) (k : Fin (t.width (t.grade i.val))) :
    let j := t.col (t.grade i.val) k.val
    val (point v) (t.Q.key i.val k.val) * digit (d.term t i.val k.val) w.val =
      expanded v t p d w i.val j := by
  let j : Col := ⟨_,(h.member (h.col_ok i).1 k).1⟩
  have s : t.grade j.val = t.grade i.val := (h.member (h.col_ok i).1 k).2.1
  have a := (pair_digit h e i k.val w).1
  dsimp only at a ⊢
  have key : t.Q.key i.val k.val =
      pairMark (row Tables.cols i.val) + pairMark (row Tables.cols j.val) := by
    rw [Chart.Q]
    dsimp only
    rw [ite_eq_left i.isLt,(h.col_ok i).2.2.1, ← (h.col_ok j).2.2.1]
  rw [key,val_plus _ (fun b _ => (Nat.add_le_add (nibble_pair _ b) (nibble_pair _ b)).trans_lt
    (by decide)),Data.term,ite_eq_left i.isLt,a,expanded,Nat.cast_add,Nat.cast_mul,Nat.cast_sum]
  congr 2
  unfold mass
  apply Finset.sum_congr rfl
  intro r _
  rw [Nat.cast_mul,e.left_eq j s r]

theorem missing (w : Fin lanes) (i j : Col) (ne : t.grade j.val ≠ t.grade i.val) :
    expanded v t p d w i.val j.val = 0 := by
  have zero (r : Fin (t.len (t.grade i.val))) :
      (SymFourth.rawCoeff p (t.pivot (t.grade i.val) r.val) j.val : K) = 0 := by
    rw [← cast v,raw_zero (p:=p) h i j ne r,map_zero,map_zero]
  simp only [expanded,mass,trace_zero h e i j ne,zero,Nat.cast_zero,zero_mul,
    Finset.sum_const_zero,add_zero,mul_zero]

theorem compact (w : Fin lanes) (i : Col) :
    (∑ k : Fin (t.width (t.grade i.val)), val (point v) (t.Q.key i.val k.val) *
      digit (d.term t i.val k.val) w.val) =
    ∑ j : Col, expanded v t p d w i.val j.val := by
  rw [← h.sum i (expanded v t p d w i.val) (missing v h e w i)]
  exact Finset.sum_congr rfl fun k _ => pair_eq v h e w i k

omit e in
theorem mass_zero (van : ∀ i, v (Macaulay.generator Marked.chart p i) = 0)
    {l : Letter} (nz : v (X l) ≠ 0) (w : Fin lanes) (i : Col) :
    ∑ j : Col, quad v i.val * quad v j.val * mass t p d w i.val j.val = 0 := by
  simp only [mass,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro r _
  let a : Fin 128 := ⟨_,(h.pivot (h.col_ok i).1 r).1⟩
  have b := pivot_zero v van nz a
  rw [← mul_zero (quad v i.val), ← zero_mul (digit (Bank.fetch d.weights (d.off i.val+r.val)) w.val : K),
      ← b,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [a]
  ring

end Checked
end SP03.SymPower
end
