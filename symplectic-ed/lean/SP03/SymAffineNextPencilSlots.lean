module
public import SP03.SymAffineNextPencilDigits
public import SP03.SymAffineNextPencilSubtract

/-! The 148 special quintics are products by the second invariant.
The other quintics are products by the first invariant. Exchanging the
two multipliers recovers every needed multiplication row in the list
of 1717 slots, with error in the actual fifth filtered piece. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.Next.P6
open High.Dense SymRank Matrix
open SymHidden (row between)
open _root_.SP03.SymmetricCut.Compressed.Pencil
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def W (j : J) := image (four ⟨j.val,by omega⟩)
def P (j : T) := image (low ⟨j.val,by omega⟩)
abbrev H := image ∘ high
def special (j : I) : J := ⟨894 + j.val,by omega⟩

def slot (j : L) :=
  if a : j.val < 148 then g 1 * P ⟨j.val,by omega⟩ else g 0 * P ⟨j.val-148,by omega⟩

theorem front (i : I) : slot (Fin.castAdd 1569 i) = g 1 * P (Fin.castAdd 1421 i) := by
  rw [slot,dite_eq_left (show (Fin.castAdd 1569 i).val < 148 from i.isLt)]
  rfl

theorem back (t : T) : slot (Fin.natAdd 148 t) = g 0 * P t := by
  rw [slot,dite_eq_right (show ¬(Fin.natAdd 148 t).val < 148 by simp)]
  congr 2
  apply Fin.ext
  simp

theorem last (i : Size) : slot (Fin.natAdd 1497 i) = H i := by
  let t := Fin.natAdd 1349 i
  have eq : (Fin.natAdd 1497 i : L) = Fin.natAdd 148 t :=
    Fin.ext (by simp [t]; omega)
  rw [eq,back]
  exact (High.extract6 i ⟨t.val,by unfold t;omega⟩ rfl).symm

theorem Pfront (i : I) : P (Fin.castAdd 1421 i) = g 1 * W (special i) :=
  High.extract1 _ _ i.isLt rfl

theorem Pback (j : J) : P (Fin.natAdd 148 j) = g 0 * W j :=
  High.extract0 _ _ j.isLt rfl

theorem row_unit {n c : ℕ} (hc : c < High.Dense.base) (i : Fin n) (v : Fin n → Alg) :
    (∑ j : Fin n, (lane (unitAt c i.val) j.val : k) • v j) = (c : k) • v i := by
  simp only [lane_unit hc,Fin.val_inj,apply_ite Nat.cast,Nat.cast_zero,ite_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem bottom_row {a z : Table} (e : between 0 1421 (bottom a z)) (j : J) :
    applyRow (expanded z) slot (Fin.natAdd 148 j) = g 0 * applyRow (beta a) P j := by
  have v := beq_iff_eq.mp (e j.val (Nat.zero_le _) j.isLt)
  let d := widen 10 1569 (row a j.val)
  have f (i : I) : lane (shift 148 d) i.val = 0 := by
    rw [← zero_add (shift 148 d),lane_left i.isLt]
    simp [lane]
  have b (t : T) : lane (shift 148 d) (148+t.val) = SymHidden.read (row a j.val) t.val := by
    rw [← zero_add (shift 148 d),lane_right (by positivity : (0:ℕ)<High.Dense.base^148)]
    exact widen10 _ t.isLt
  rw [applyRow,Fin.sum_univ_add (a:=148) (b:=1569),applyRow,Finset.mul_sum]
  change row z (148+j.val) = shift 148 d at v
  simp only [expanded,mat34,matrix34,of_apply,Fin.val_natAdd,Fin.val_castAdd,v,f,b,
    Nat.cast_zero,zero_smul,Finset.sum_const_zero,zero_add,back,mul_smul_comm,beta,mat10,matrix10]

def Action (z : Table) (i : Fin 11) : Prop :=
  ∀ t : T, g i * P t - applyRow (expanded z) slot t ∈ U₅

theorem beta_entry {a : Table} {i : Fin 11} (b : High.Beta.Valid a i) (j : J) :
    g i * W j - applyRow (beta a) P j ∈ sector 4 := b j

theorem base_product {a : Table} {i r : Fin 11} (b : High.Beta.Valid a i) (j : J) :
    g r * (g i * W j) - g r * applyRow (beta a) P j ∈ U₅ := by
  rw [← mul_sub]
  exact (recurrence 2).ge (step_times (beta_entry b j) r)

theorem twice {a z : Table} {i r : Fin 11} (b : High.Beta.Valid a i)
    (act : Action z r) (j : J) :
    g r * (g i * W j) - applyRow (beta a * expanded z) slot j ∈ U₅ := by
  have u := U₅.add_mem (base_product (r:=r) b j)
    (transfer_row U₅ (beta a) (x:=g r) (v:=P) (C:=expanded z) (p:=slot) act j)
  rwa [sub_add_sub_cancel] at u

theorem lower {a z : Table} {i : Fin 11} (b : High.Beta.Valid a i)
    (test : between 0 1421 (bottom a z)) (j : J) :
    g i * P (Fin.natAdd 148 j) - applyRow (expanded z) slot (Fin.natAdd 148 j) ∈ U₅ := by
  rw [bottom_row test,Pback,mul_left_comm]
  exact base_product b j

theorem second {a y : Table} (b : High.Beta.Valid a 1)
    (test : between 0 1421 (bottom a y)) (first : between 0 148 (init y)) :
    Action y 1 := by
  intro t
  refine Fin.addCases (m:=148) (n:=1421) (fun i => ?_) (lower b test) t
  have h := beq_iff_eq.mp (first i.val (Nat.zero_le _) i.isLt)
  have r : applyRow (expanded y) slot (Fin.castAdd 1421 i) = g 1 * P (Fin.castAdd 1421 i) := by
    simp only [applyRow,expanded,mat34,matrix34,of_apply,Fin.val_castAdd,h]
    have e := row_unit (by decide : 1<High.Dense.base) (Fin.castAdd 1569 i) slot
    simpa only [Nat.cast_one,one_smul,front,Fin.val_castAdd] using e
  rw [r,sub_self]
  exact U₅.zero_mem

theorem other {a y z : Table} {i : Fin 11}
    (b : High.Beta.Valid a i) (act : Action y 1) (valid : rightOK 1569 1717 y = true)
    (test : between 0 1421 (bottom a z)) (first : between 0 148 (P6.top a y z)) :
    Action z i := by
  intro t
  refine Fin.addCases (m:=148) (n:=1421) (fun j => ?_) (lower b test) t
  have e : (matrix10 (fun m => row a (894+m)) : Matrix I T k) * expanded y =
      (matrix34 (row z) : Matrix I L k) := cert (by decide) valid first
  have h (d : L) : expanded z (Fin.castAdd 1421 j) d = (beta a * expanded y) (special j) d :=
    (congrFun (congrFun e j) d).symm
  rw [eq_row slot h,Pfront,mul_left_comm]
  exact twice b act (special j)

#print axioms second
#print axioms other
end SP03.SymAffine.Next.P6
end
