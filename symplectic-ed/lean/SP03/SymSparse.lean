module
public import SP03.SymSparseCheck

/-! Each term in a sparse row cancels the selected digit of a packed
dense remainder. The test ends only when the remainder vanishes.
The resulting identity holds for every input vector. -/
@[expose] public section
namespace SP03.SymSparse
open SymHidden SymBoundary SymmetricCut.Place.TracePole.Macaulay.Steps
set_option maxHeartbeats 400000
set_option maxRecDepth 8000

theorem shifted (v t k : ℕ) :
    read (read v t <<< (10*t)) k = if k=t then read v t else 0 := by
  by_cases h : k=t
  · subst k
    rw [ite_eq_left rfl,SymHidden.read,Nat.shiftLeft_shiftRight]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  rw [ite_eq_right h]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [SymHidden.read,show 1024 = (2:ℕ)^10 from rfl,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.zero_testBit]
  by_cases a : i < 10
  · by_cases b : 10*k+i ≥ 10*t
    · have c : ¬10*k+i-10*t < 10 := by omega
      simp [c]
    simp [b]
  simp [a]

theorem erased (v t k : ℕ) :
    read (erase v t) k = if k=t then 0 else read v k := by
  have e (x y : ℕ) : read (x ^^^ y) k = read x k ^^^ read y k := by
    unfold SymHidden.read
    rw [Nat.shiftRight_xor_distrib,show 1024 = (2:ℕ)^10 from rfl,Nat.xor_mod_two_pow]
  rw [erase,e,shifted]
  split <;> simp_all

def dense (v : ℕ) (z : Fin 400 → F) : F := ∑ k, -(read v k.val : F) * z k

theorem take (v : ℕ) (t : Fin 400) (z : Fin 400 → F) :
    dense v z = -(read v t.val : F) * z t + dense (erase v t.val) z := by
  let a := -(read v t.val : F) * z t
  have e (k : Fin 400) : -(read v k.val : F) * z k =
      (if k = t then a else 0) + -(read (erase v t.val) k.val : F) * z k := by
    simp only [erased,Fin.val_inj]
    by_cases h : k=t <;> simp [h,a]
  unfold dense
  rw [Finset.sum_congr rfl (fun k _ => e k),Finset.sum_add_distrib]
  simp [a]

theorem test_ok {n w v : ℕ} (h : test n w v = true) (z : Fin 400 → F) :
    dense v z = tsum n w z := by
  induction n generalizing w v with
  | zero =>
    simp [test] at h
    simp [dense,h.2,SymHidden.read,tsum]
  | succ n ih =>
    by_cases e : w = 0
    · simp [test,e] at h
      simp [e,h,dense,SymHidden.read,tsum]
    rw [test,ite_eq_right e] at h
    have h' := Bool.and_eq_true_iff.mp h
    have b : (w%1024 + read v (target w).val) % 1009 = 0 := beq_iff_eq.mp h'.1
    have c : -(read v (target w).val : F) = ((w%1024 : ℕ) : F) := by
      symm
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add,← ZMod.natCast_mod,b,Nat.cast_zero]
    rw [take v (target w),c,tsum,ite_eq_right e]
    rw [ih (v:=erase v (target w).val) (w:=w >>> 20) h'.2]

theorem single (t : Fin 400) (z : Fin 400 → F) :
    tsum 96 (1+1024*t.val) z = z t := by
  have a : target (1+1024*t.val) = t := Fin.ext (by simp only [target]; omega)
  have b : (1+1024*t.val) >>> 20 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have c : (1+1024*t.val)%1024 = 1 := by omega
  have d : tsum 95 0 z = 0 := by rw [tsum,ite_eq_left rfl]
  rw [tsum,ite_eq_right (by omega : 1+1024*t.val ≠ 0),a,b,c,d,Nat.cast_one,one_mul,add_zero]

theorem reduction_dot (p : Bool) (j : Fin 528) (z : Fin 400 → F) :
    ∑ k, reduction (if p then Tables.rem1 else Tables.rem0) j k * z k =
      tsum 96 (rowCode p j.val) z := by
  let s := if p then Tables.rem1 else Tables.rem0
  change (∑ k, SymBoundary.reduction s j k * z k) = _
  by_cases h : j.val < 128
  · have cert : all 128 (check p) = true := by
      cases p
      · exact pivots0
      exact pivots1
    have e (k : Fin 400) : SymBoundary.reduction s j k =
        -(read (row s j.val) k.val : F) := by
      rw [SymBoundary.reduction,dite_eq_left h]
      rfl
    simp only [rowCode,ite_eq_left h,e]
    exact test_ok (each cert j.val h) z
  let t : Fin 400 := ⟨j.val-128,by omega⟩
  have e (k : Fin 400) : SymBoundary.reduction s j k = if t = k then 1 else 0 := by
    rw [SymBoundary.reduction,dite_eq_right h]
    change (if t.val = k.val then (1 : F) else 0) = _
    simp only [Fin.val_inj]
  rw [rowCode,ite_eq_right h]
  refine Eq.trans ?_ (single t z).symm
  simp [e,ite_mul]

theorem number_eq (i l : Letter) :
    number i.val l.val =
      (if i ≤ l then pos Tables.idx i l else pos Tables.idx l i).val := by
  have e := beq_iff_eq.mp (each (each positions i.val i.isLt) l.val l.isLt)
  by_cases h : i ≤ l
  · simpa only [ite_eq_left h,ite_eq_left (show i.val ≤ l.val from h),pos] using e
  simpa only [ite_eq_right h,ite_eq_right (show ¬i.val ≤ l.val from h),pos] using e

theorem dot (p : Bool) (i l : Letter) (z : Fin 400 → F) :
    ∑ k, firstTable p i l k * z k = tsum 96 (code p i.val l.val) z := by
  rw [code,number_eq]
  exact reduction_dot p _ z

#print axioms dot
end SP03.SymSparse
end
