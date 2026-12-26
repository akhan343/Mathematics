module
public import SP03.SymAffineNextPencilSlots

/-! Commutation gives relations among the 1717 slots. A single packed
product takes their first 1497 rows to minus the identity on the first
1497 slots, and simultaneously records their 220 surviving coefficients.
No independence of the last 220 slots is required. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.Next.P6
open High.Dense SymRank Matrix
open SymHidden (row between)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

structure Leading : Prop where
  b1 : High.Beta.Valid High.Beta.a1 1
  b2 : High.Beta.Valid High.Beta.a2 2
  b3 : High.Beta.Valid High.Beta.a3 3

variable {a b c y z t x w : Table}

theorem cross_mem {l : Fin 11} (i : R) (j : J)
    (a₁ : High.Beta.Valid b 1) (a₂ : High.Beta.Valid a l)
    (hy : Action y 1) (hz : Action z l)
    (vy : rightOK 1569 1717 y = true) (vz : rightOK 1569 1717 z = true)
    (test : compareRow a b y z c i.val j.val = true) :
    applyRow (relations c) slot i ∈ U₅ := by
  have e₁ := twice a₁ hz j
  have e₂ := twice a₂ hy j
  rw [mul_left_comm] at e₁
  have u := U₅.sub_mem e₁ e₂
  rw [sub_sub_sub_cancel_left] at u
  have eq (d : L) := diff_row (i:=i) (j:=j) vy vz test d
  simpa only [applyRow,eq,sub_smul,Finset.sum_sub_distrib] using u

theorem commuting (h : Leading) (hy : Action y 1) (hz : Action z 2) (ht : Action t 3)
    (vy : rightOK 1569 1717 y = true) (vz : rightOK 1569 1717 z = true)
    (vt : rightOK 1569 1717 t = true) (test : between 0 1497 (difference y z t c)) :
    ∀ i : R, applyRow (relations c) slot i ∈ U₅ := by
  intro i
  have e := test i.val (Nat.zero_le _) i.isLt
  rw [difference] at e
  split at e
  · exact cross_mem i ⟨i.val,by omega⟩ h.b1 h.b2 hy hz vy vz e
  exact cross_mem i ⟨i.val-894,by omega⟩ h.b1 h.b3 hy ht vy vt e

abbrev chosen (x w : Table) := (matrix34 (select x w) : Matrix R Size k)
abbrev lifted (x w : Table) := (matrix34 (transformed x w) : Matrix R L k)

theorem first_block (x w : Table) (i : R) :
    (∑ j : R, lifted x w i (Fin.castAdd 220 j) • slot (Fin.castAdd 220 j)) =
    -slot (Fin.castAdd 220 i) := by
  have e := row_unit (by decide : 1008 < High.Dense.base) i
    (fun j => slot (Fin.castAdd 220 j))
  have c : (1008 : k) = -1 := by decide
  have f (j : R) : lifted x w i (Fin.castAdd 220 j) =
      (lane (unitAt 1008 i.val) j.val : k) :=
    congrArg Nat.cast (lane_left j.isLt _ _)
  simpa only [f,Nat.cast_ofNat,c,neg_one_smul] using e

theorem last_block (x w : Table) (i : R) :
    (∑ j : Size, lifted x w i (Fin.natAdd 1497 j) • slot (Fin.natAdd 1497 j)) =
    applyRow (chosen x w) H i := by
  have f (j : Size) : lifted x w i (Fin.natAdd 1497 j) = chosen x w i j :=
    congrArg Nat.cast (lane_right (shift_small i.isLt (by decide : 1008<High.Dense.base)) _ _)
  simp only [applyRow,f,last]

def Known (x w : Table) : Prop :=
  ∀ i : R, slot (Fin.castAdd 220 i) - applyRow (chosen x w) H i ∈ U₅

theorem reduce (null : ∀ i : R, applyRow (relations c) slot i ∈ U₅)
    (valid : rightOK 1497 1717 c = true) (inv : between 0 1497 (P6.inverse a c x w)) :
    Known x w := by
  have e : weights a * relations c = lifted x w := cert (by decide) valid inv
  intro i
  have v := row_mem U₅ (weights a) _ null i
  rw [row_mul,e] at v
  have f : applyRow (lifted x w) slot i = -slot (Fin.castAdd 220 i) +
      applyRow (chosen x w) H i := by
    rw [applyRow,Fin.sum_univ_add (a:=1497) (b:=220),first_block,last_block]
  rw [f] at v
  simpa only [neg_add_rev,neg_neg,sub_eq_add_neg,add_comm] using U₅.neg_mem v

#print axioms commuting
#print axioms reduce
end SP03.SymAffine.Next.P6
end
