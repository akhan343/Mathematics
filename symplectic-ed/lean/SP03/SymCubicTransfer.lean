module
public import SP03.SymCubicCheck
public import SP03.SymSparse
public import SP03.SymPosition
public import SP03.SymGradeResult

/-! Check only the digit indexed by the requested monomial. Every nonzero
term in a quadratic reduction preserves the character, so the same digit
is valid throughout both expansions. -/
@[expose] public section
namespace SP03.SymCubic
open SymHidden SymWord
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open SymBoundary SymBoundary.Tail SymBoundary.Tail.Cubic SymPosition
open SymmetricCut.Place.TracePole.Macaulay.Steps
open scoped Classical

variable {L : Lists} {p : Bool} {s : Store} {blocks : ℕ → Block}
    (index : Lookup L p blocks) (ok : between 1 32 (line s p))

include ok in
theorem lookup_ok (i : Letter) (nz : i ≠ 0) (j : Fin 400) :
    lookup s p i.val j.val = true :=
  each (ok _ (Nat.pos_of_ne_zero (fun e => nz (Fin.ext e))) i.isLt) _ j.isLt

include ok in
theorem good (i : Letter) (nz : i ≠ 0) : Good (s.get i.val) := by
  intro j hj
  have h := lookup_ok ok i nz ⟨j,hj⟩
  simp only [lookup] at h
  split at h
  · exact reduce_valid h
  exact (Bool.and_eq_true_iff.mp h).1

include index ok

theorem expand_eq (i j l : Letter) (nz : i ≠ 0) (k : Missing L)
    (same : Cubic.tag i ^^^ Cubic.tag j ^^^ Cubic.tag l = slotGrade k.val)
    (ih : ∀ u : Fin 400, Cubic.tag i ^^^ grade u = slotGrade k.val →
      coords L p i u k = (digit (s.get i.val u.val) (position p k) : F)) :
    expansion L p i j l k = (digit (value s p i.val j.val l.val) (position p k) : F) := by
  rw [value,combo_eq (good ok i nz) le_rfl _ _ (index.bound k),← SymSparse.dot p j l]
  rw [expansion,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases h : firstTable p j l u = 0
  · rw [h,zero_mul,zero_mul]
  rw [ih u (by rw [← first_grade p j l u h,← Nat.xor_assoc]; exact same)]

theorem coords_eq (i : Letter) (nz : i ≠ 0) (k : Missing L) (j : Fin 400)
    (same : Cubic.tag i ^^^ grade j = slotGrade k.val) :
    coords L p i j k = (digit (s.get i.val j.val) (position p k) : F) := by
  induction i using WellFounded.induction (measure order).wf generalizing j with
  | h i ih =>
    have h := lookup_ok ok i nz j
    obtain ⟨ha,hb,n⟩ := pair_ok j
    simp only [lookup,ha,hb] at h
    rw [coords]
    by_cases e : (links j).1.val < i.val
    · have lt : order (links j).1 < order i := by
        rw [order,ite_eq_right n,order,ite_eq_right nz]
        exact e
      rw [dite_eq_left lt]
      rw [ite_eq_left e] at h
      have tagEq : Cubic.tag (links j).1 ^^^ Cubic.tag i ^^^ Cubic.tag (links j).2 =
          slotGrade k.val := by
        rw [Nat.xor_comm (Cubic.tag (links j).1),Nat.xor_assoc]
        exact same
      exact (expand_eq index ok _ i _ n k tagEq (ih _ lt n)).trans
        (reduce_ok h _ (index.bound k))
    · have le : ¬order (links j).1 < order i := by
        rw [order,ite_eq_right n,order,ite_eq_right nz]
        exact e
      rw [ite_eq_right e] at h
      rw [dite_eq_right le,beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2,unit_ok _ _ (index.bound k)]
      exact index.canonical i j nz (le_of_not_gt e) k same

theorem commutation_eq {t r : ℕ} (test : compare s p t r = true) (k : Missing L)
    (same : jobGrade t = slotGrade k.val) :
    commutation L p t k = (read r (position p k) : F) := by
  let i : Letter := ⟨t%32,Nat.mod_lt _ (by decide)⟩
  let j : Letter := ⟨t/32%32,Nat.mod_lt _ (by decide)⟩
  let l : Letter := ⟨t/1024%32,Nat.mod_lt _ (by decide)⟩
  simp only [compare,Bool.and_eq_true,decide_eq_true_eq] at test
  have ni : i ≠ 0 := fun e => test.1.1 (congrArg Fin.val e)
  have nj : j ≠ 0 := fun e => test.1.2 (congrArg Fin.val e)
  have a : Cubic.tag i ^^^ Cubic.tag j ^^^ Cubic.tag l = slotGrade k.val := same
  have b : Cubic.tag j ^^^ Cubic.tag i ^^^ Cubic.tag l = slotGrade k.val := by
    rw [Nat.xor_comm (Cubic.tag j)]
    exact a
  change expansion L p i j l k - expansion L p j i l k = _
  rw [expand_eq index ok _ _ _ ni k a (coords_eq index ok i ni k),
      expand_eq index ok _ _ _ nj k b (coords_eq index ok j nj k)]
  exact diff_ok (good ok i ni) (good ok j nj) test.2 _ (index.bound k)

theorem inside (h : between 0 8 (group s p blocks)) (g : Fin 8) :
    Inside L p (blocks g.val) := by
  intro i k same
  rw [index.rhs g i k same]
  exact commutation_eq index ok (each (h _ (Nat.zero_le _) g.isLt) _ i.isLt) k same

#print axioms inside
end SP03.SymCubic
end
