module
public import SP03.SymPowerExpand

/-! At a projective solution the quadratic and trace terms vanish. What
remains in each of the 1192 columns is an identity in products of a
coordinate and a triple. -/
@[expose] public section
noncomputable section
namespace SP03.SymPower
open SymHidden
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
open SymBoundary SymBoundary.Tail MvPolynomial
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps


def TraceRow (p : Bool) : Prop :=
  (∑ i : Col, ∑ k : Col, (SymHidden.read (row (Trace.table p) i.val) k.val : F) •
    (mon Tables.cols i * mon Tables.cols k)) ∈ rel p 4

variable {K : Type} [Field K] (v : R →+* K)
variable {t : Chart} {u : Index} {d : Data} {m : Shift.Maps} {p : Bool}

theorem split_Q (f : ℕ → ℕ → K) :
    (∑ i : Fin t.Q.n, ∑ k : Fin (t.Q.width i.val), f i.val k.val) =
    (∑ i : Col, ∑ k : Fin (t.width (t.grade i.val)), f i.val k.val) +
    (∑ i : Fin 10, ∑ k : Fin 430, f (528+i.val) k.val) := by
  change (∑ i : Fin (528+10), ∑ k : Fin (t.Q.width i.val), f i.val k.val) = _
  rw [Fin.sum_univ_add (a:=528) (b:=10) (fun i => ∑ k : Fin (t.Q.width i.val), f i.val k.val)]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun n => ∑ k : Fin n, f i.val k.val)
      (show t.Q.width i.val = t.width (t.grade i.val) from ite_eq_left i.isLt)
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun n => ∑ k : Fin n, f (528+i.val) k.val)
    (show t.Q.width (528+i.val) = 430 from ite_eq_right (by omega : ¬528+i.val < 528))

def Side (t : Chart) (d : Data) (g : Letter → K) (w : Fin lanes) : K :=
  ∑ i : Fin 10, ∑ k : Fin 430, g (axis i) * val g (t.triples k.val) *
    digit (d.side i.val k.val) w.val

namespace Checked
variable (h : Form t u) (e : Checked t u p d m)
include h e

theorem trace_zero_at (van : ∀ i, v (Macaulay.generator Marked.chart p i) = 0)
    {l : Letter} (nz : v (X l) ≠ 0) (tr : TraceRow p) (w : Fin lanes) :
    ∑ i : Col, ∑ j : Col, expanded v t p d w i.val j.val = 0 := by
  have a := SymFlag.valid_zero v van nz (by decide : 4 ≤ 12) tr
  simp only [map_sum,MvPolynomial.smul_eq_C_mul,map_mul,cast] at a
  simp only [expanded,mul_add,Finset.sum_add_distrib,mass_zero v h van nz,
     zero_add]
  rw [← zero_mul (digit d.extra w.val : K),← a]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [quad_ok,quad_ok,e.trace_eq]
  ring

theorem reductions_at (vfy : t.Q.Verified) (lim : between 0 7280 (budget t))
    (van : ∀ i, v (Macaulay.generator Marked.chart p i) = 0)
    {l : Letter} (nz : v (X l) ≠ 0) (tr : TraceRow p) (w : Fin lanes) :
    Side t d (point v) w = 0 := by
  let f (i k : ℕ) := (digit (d.term t i k) w.val : K)
  have zero (k : Fin t.Q.count) :
      ∑ j : Fin (t.Q.size k.val),
        f (Plan.a (t.Q.back k.val j.val)) (Plan.b (t.Q.back k.val j.val)) = 0 := by
    have a := congrArg (fun c : F => v (C c)) (quartic_zero h e vfy lim k w)
    simp only [map_sum,cast,map_zero] at a
    exact a
  have a := vfy.grouped (val (point v)) f
  rw [split_Q (t:=t) (fun i k => val (point v) (t.Q.key i k) * f i k)] at a
  simp only [zero,mul_zero,Finset.sum_const_zero] at a
  dsimp only [f] at a
  simp only [compact v h e w, trace_zero_at v h e van nz tr w,zero_add] at a
  rw [← a]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  have key : t.Q.key (528+i.val) k.val = mark (letter i.val) + t.triples k.val := by
    simp only [Chart.Q,ite_eq_right (by omega : ¬528+i.val < 528),Nat.add_sub_cancel_left]
  rw [key,val_side h,Data.term,ite_eq_right (by omega : ¬528+i.val < 528),
    Nat.add_sub_cancel_left]

#print axioms reductions_at
end Checked
end SP03.SymPower
end
