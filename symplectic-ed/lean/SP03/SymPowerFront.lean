module
public import SP03.SymPowerQuartic
public import SP03.SymPowerSum

/-! Multiply each quartic equality by its witness monomial and sum.
The two batches use an auxiliary letter, evaluated first at zero,
then at one. Terms divisible by that letter and by X₁ vanish in
both evaluations. This proves X₁¹³ = 0, then X₂⁷ = 0. -/
@[expose] public section
noncomputable section
namespace SP03.SymPower
open SymHidden
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
open SymBoundary SymBoundary.Tail MvPolynomial
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps

variable {K : Type} [Field K]
variable {t : Chart} {u : Index} {d : Data} {m : Shift.Maps} {p : Bool}

def auxPoint (g : Letter → K) (z : K) (i : Letter) := if i = 0 then z else g i

theorem aux_one (g : Letter → K) (z : K) :
    val (auxPoint g z) (10*mark 1) = (g 1)^10 := by
  exact val_pure (auxPoint g z) (1 : Letter) (k:=10) (by decide)

theorem aux_two (g : Letter → K) (z : K) :
    val (auxPoint g z) (1+4*mark 2) = z*(g 2)^4 := by
  have e : val (auxPoint g z) 1 = z := val_mark _ (0 : Letter)
  have b (j : ℕ) (hj : j < 32) : nibble 1 j + nibble (4*mark 2) j < 16 := by
    rw [nibble_pure _ _ (by decide)]
    have r : nibble 1 j ≤ 1 := nibble_mark 0 j
    split <;> omega
  rw [val_plus _ b,e]
  exact congrArg (z * ·) (val_pure (auxPoint g z) (2 : Letter) (k:=4) (by decide))

theorem collect (g : Letter → K) (z : K) (h : Form t u)
    (a : ∀ w, Side t d g w = 0) :
    (∑ k : Fin 430, val g (t.triples k.val) *
      ∑ i : Fin 10, ∑ w : Fin lanes,
      val (auxPoint g z) (t.L.key w.val i.val) * digit (d.side i.val k.val) w.val) = 0 := by
  have r : ∑ w : Fin lanes, val (auxPoint g z) (Bank.fetch t.shifts w.val) *
      Side t d g w = 0 := Finset.sum_eq_zero fun w _ => by rw [a,mul_zero]
  rw [← r]
  simp only [Side,Finset.mul_sum,val_key h,auxPoint,ite_eq_right (axis_pos _)]
  rw [Finset.sum_comm, Finset.sum_comm (f:=fun w : Fin lanes => fun i : Fin 10 => _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem head_sum (g : Letter → K) (z : K) (h : Form t u) :
    (∑ k : Fin 430, val g (t.triples k.val) *
      ((if k.val=429 then val (auxPoint g z) (10*mark 1) else 0) +
       (if k.val=350 then val (auxPoint g z) (1+4*mark 2) else 0))) =
      (g 1)^13 + z*(g 2)^7 := by
  have e (k : Fin 430) : k.val=429 ↔ k=⟨429,by decide⟩ := ⟨fun eq => Fin.ext eq,fun eq => congrArg Fin.val eq⟩
  have f (k : Fin 430) : k.val=350 ↔ k=⟨350,by decide⟩ := ⟨fun eq => Fin.ext eq,fun eq => congrArg Fin.val eq⟩
  simp only [aux_one,aux_two,mul_add,e,f,mul_ite,mul_zero,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,h.one,h.two]
  have a : val g (3*mark 1) = g 1^3 := val_pure g (1 : Letter) (k:=3) (by decide)
  have b : val g (3*mark 2) = g 2^3 := val_pure g (2 : Letter) (k:=3) (by decide)
  rw [a,b]
  ring

namespace Checked
variable (h : Form t u) (e : Checked t u p d m)
include h e

theorem powers (g : Letter → K) (z : K) (charK : (1009 : K) = 0)
    (ok : Shift.Sound m t) (skip : z = 0 ∨ g 1 = 0)
    (a : ∀ w, Side t d g w = 0) : (g 1)^13 + z*(g 2)^7 = 0 := by
  have sk : auxPoint g z 0 = 0 ∨ auxPoint g z 1 = 0 := skip
  have q (k : Fin 430) := Shift.transfer (val (auxPoint g z)) charK
    (val_skip _ sk) ok (e.sums _ (Nat.zero_le _) k.isLt) (fun i hi => e.goodH i hi _ k.isLt)
  have r := congrArg (fun f : Fin 430 → K => ∑ k : Fin 430, val g (t.triples k.val) * f k)
    (funext q)
  simp only [mul_add,Finset.sum_add_distrib,mul_zero,Finset.sum_const_zero,
    collect g z h a,zero_add] at r
  rw [← head_sum g z h]
  simpa only [mul_add,Finset.sum_add_distrib] using r

theorem front (vfy : t.Q.Verified) (lim : between 0 7280 (budget t))
    (ok : Shift.Sound m t) (tr : TraceRow p) : SymFlag.Front p := by
  intro K _ v van
  have one : point v 1 = 0 := by
    by_contra nz
    have b := powers h e (point v) 0 (char v) ok (Or.inl rfl)
      (reductions_at v h e vfy lim van nz tr)
    rw [zero_mul, add_zero] at b
    exact pow_ne_zero _ nz b
  refine ⟨one,?_⟩
  by_contra nz
  have b := powers h e (point v) 1 (char v) ok (Or.inr one)
    (reductions_at v h e vfy lim van nz tr)
  rw [one,zero_pow (by decide : 13 ≠ 0),zero_add,one_mul] at b
  exact pow_ne_zero _ nz b

#print axioms front
end Checked
end SP03.SymPower
end
