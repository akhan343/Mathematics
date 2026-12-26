module
public import SP03.SymBoundaryRows
public import SP03.SymBoundaryProduct

/-! Identifying the ordered expansion with the 528 commutative columns.
The column ordering is supplied as data and certified in both directions. -/
@[expose] public section
noncomputable section
namespace SP03.SymBoundary
open Matrix MvPolynomial PrimeFiber PrimeLift SymHidden
open SymmetricCut.Compressed SymmetricCut.Place.TracePole
open Macaulay Macaulay.Steps Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def pair (cols : Array ℕ) (j : Fin 528) : Letter × Letter :=
  (⟨(row cols j.val / 32)%32, Nat.mod_lt _ (by decide : 0<32)⟩,
   ⟨row cols j.val % 32, Nat.mod_lt _ (by decide : 0<32)⟩)

def pos (idx : Array ℕ) (a b : Letter) : Fin 528 :=
  ⟨row idx (32*a.val+b.val) % 528,Nat.mod_lt _ (by decide)⟩

def mon (cols : Array ℕ) (j : Fin 528) : R :=
  X (pair cols j).1 * X (pair cols j).2

def polarize (f : Letter → Letter → F) (a b : Letter) :=
  f a b + if a=b then 0 else f b a

theorem upper_sum (f : Letter → Letter → F) :
    evalQ f = ∑ x : Letter × Letter with x.1 ≤ x.2,
      polarize f x.1 x.2 • ((X x.1 : R) * X x.2) := by
  let z (a b : Letter) := f a b • ((X a : R) * X b)
  have split (a b : Letter) :
      (if a ≤ b then polarize f a b • ((X a : R) * X b) else 0) =
        (if a ≤ b then z a b else 0) + (if a < b then z b a else 0) := by
    by_cases e : a ≤ b
    · rw [ite_eq_left e,ite_eq_left e,polarize]
      rcases e.eq_or_lt with h|h
      · subst b
        simp [z]
      rw [ite_eq_left h,ite_eq_right h.ne,add_smul]
      unfold z
      rw [mul_comm (X b : R) (X a)]
    · simp [e,show ¬a < b from fun k => e k.le]
  rw [Finset.sum_filter,Fintype.sum_prod_type,evalQ]
  simp only [split,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun a b : Letter => if a < b then z b a else 0),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rcases le_or_gt a b with h|h
  · simp [h,not_lt.mpr h,z]
  · simp [h,not_le.mpr h,z]

variable {cols idx : Array ℕ} (sh : shape cols idx = true)
include sh

theorem pair_spec (j : Fin 528) :
    (pair cols j).1.val = row cols j.val/32 ∧
    (pair cols j).1 ≤ (pair cols j).2 ∧
    pos idx (pair cols j).1 (pair cols j).2 = j := by
  have h := each (Bool.and_eq_true_iff.mp sh).1 _ j.isLt
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have e : row cols j.val / 32 < 32 := by omega
  refine ⟨Nat.mod_eq_of_lt e,?_,?_⟩
  · change (row cols j.val / 32)%32 ≤ row cols j.val%32
    rw [Nat.mod_eq_of_lt e]
    exact h.1
  apply Fin.ext
  change row idx (32*((row cols j.val / 32)%32) + row cols j.val%32) % 528 = j.val
  rw [Nat.mod_eq_of_lt e,Nat.div_add_mod,h.2,Nat.mod_eq_of_lt j.isLt]

theorem pair_pos (a b : Letter) (ab : a ≤ b) : pair cols (pos idx a b) = (a,b) := by
  have ha : a.val < 32 := a.isLt
  have hb : b.val < 32 := b.isLt
  have h := each (Bool.and_eq_true_iff.mp sh).2 (32*a.val+b.val) (by omega)
  have x : (32*a.val+b.val)/32 = a.val := by omega
  have y : (32*a.val+b.val)%32 = b.val := by omega
  simp only [x,y,ite_eq_left (show a.val ≤ b.val from ab),Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq] at h
  simp only [pair,pos,Nat.mod_eq_of_lt h.1,h.2,x,y,Nat.mod_eq_of_lt ha,Fin.eta]

theorem as_cols (f : Letter → Letter → F) :
    evalQ f = ∑ j, polarize f (pair cols j).1 (pair cols j).2 • mon cols j := by
  rw [upper_sum]
  symm
  refine Finset.sum_bij' (fun j _ => pair cols j) (fun x _ => pos idx x.1 x.2)
    (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(pair_spec sh j).2.1⟩)
    (fun _ _ => Finset.mem_univ _) (fun j _ => (pair_spec sh j).2.2) ?_ (fun _ _ => rfl)
  intro x hx
  exact pair_pos sh _ _ (Finset.mem_filter.mp hx).2

theorem valid_inputs {v t b c G : Array ℕ}
    (ok : between 0 32 (frameTest v t b c))
    (test : between 0 162 (inputTest v t b c cols G)) (p : Bool)
    (r : Fin 162) (allow : r.val ≠ forbidden p) :
    (∑ j, entry G r j • mon cols j) ∈ valid Marked.chart p 2 := by
  have h := row_mem ok p r allow
  rw [as_cols sh] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  have eq := beq_iff_eq.mp (each (Bool.and_eq_true_iff.mp
    (test r.val (Nat.zero_le _) r.isLt)).2 _ j.isLt)
  have e : (pair cols j).2.val = row cols j.val%32 := rfl
  rw [entry,eq,← (pair_spec sh j).1,← e,ZMod.natCast_mod,Nat.cast_add]
  simp only [polarize,apply_ite Nat.cast,Fin.val_inj,Nat.cast_zero]

#print axioms valid_inputs
end SP03.SymBoundary
end
