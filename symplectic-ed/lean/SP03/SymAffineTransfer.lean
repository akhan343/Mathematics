module
public import SP03.SymAffineLeading

/-! Transport an equality on the 528 ordered columns to the corresponding
pivot coordinates. The two checked lookups are partial inverses. The
omitted summands have projected value in the retained span. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.Third
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber PrimeLift
open Matrix MvPolynomial
open _root_.SP03.SymmetricCut.Compressed.Pencil
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

variable {n : ℕ} {c : Bool} {cols fwd rev s a b : Array ℕ}

def toFin (h : 0<n) (v : ℕ) : Fin n := ⟨v%n,Nat.mod_lt _ h⟩

theorem val_toFin (h : 0<n) {v : ℕ} (t : v<n) : (toFin h v).val = v := Nat.mod_eq_of_lt t
theorem val_pair {v : ℕ} (t : v<528) : (pairIdx v).val = v := Nat.mod_eq_of_lt t

theorem route {E K : Type} [Field K] [AddCommGroup E] [Module K E]
    (W : Submodule K E) (h : 0<n)
    (x : Fin 528 → E) (p : Fin n → E) (v : Fin 528 → K)
    (f : Fin 528 → ℕ) (g : Fin n → ℕ)
    (valid : ∀ j, f j < n → g (toFin h (f j)) = j.val ∧ x j = p (toFin h (f j)))
    (low : ∀ j, ¬f j < n → x j ∈ W)
    (back : ∀ i, g i < 528 → f (pairIdx (g i)) = i.val)
    (row : ∑ j, v j • x j ∈ W) :
    (∑ i, (if g i < 528 then v (pairIdx (g i)) else 0) • p i) ∈ W := by
  have d : (∑ j with f j < n, v j • x j) ∈ W := by
    have l : (∑ j with ¬f j < n, v j • x j) ∈ W := by
      refine W.sum_mem fun j hj => W.smul_mem _ (low j (Finset.mem_filter.mp hj).2)
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => f j < n)] at row
    exact (W.add_mem_iff_left l).mp row
  simp only [ite_smul,zero_smul,← Finset.sum_filter]
  convert d using 1
  refine Finset.sum_bij' (fun i _ => pairIdx (g i)) (fun j _ => toFin h (f j))
    ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have e := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [back _ e]; exact i.isLt⟩
  · intro j hj
    have e := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [(valid _ e).1]; exact j.isLt⟩
  · intro i hi
    rw [back _ (Finset.mem_filter.mp hi).2]
    exact Fin.ext (val_toFin h i.isLt)
  · intro j hj
    rw [(valid _ (Finset.mem_filter.mp hj).2).1]
    exact Fin.ext (val_pair j.isLt)
  · intro i hi
    have e := back _ (Finset.mem_filter.mp hi).2
    have t : f (pairIdx (g i)) < n := e ▸ i.isLt
    rw [(valid _ t).2,e,show toFin h i.val = i from Fin.ext (val_toFin h i.isLt)]

def val (cols : Array ℕ) (i : Fin n) := image (word (pivot cols i.val))

variable (chk : Checked c n cols fwd rev s a b) (pos : 0<n)
theorem kept_in {i : ℕ} (h : i < 433) : image (word (kept i)) ∈ span433 := by
  have e : three ⟨i,h⟩ = word (kept i) := rfl
  rw [← e]
  have k := in_list k (image ∘ three) (⟨i,h⟩ : Fin 433)
  exact k

include chk

theorem classify {m : ℕ} (hm : m < width c) (j : Fin 528) :
    if loc fwd m j.val < n then
      loc rev m (loc fwd m j.val) = j.val ∧ raw c m j.val = pivot cols (loc fwd m j.val)
    else image (word (raw c m j.val)) ∈ span433 := by
  have t := SymHidden.each (chk.forward m (Nat.zero_le _) hm) j.val j.isLt
  unfold inputAt at t
  split_ifs with h
  · simpa only [ite_eq_left h,Bool.and_eq_true,beq_iff_eq] using t
  rw [ite_eq_right h] at t
  split at t
  · rename_i e
    rw [beq_iff_eq.mp t]
    apply kept_in
    omega
  have q : jointWord (raw c m j.val) ≠ true := by simpa [key_joint] using t
  rw [image,LinearMap.comp_apply,AlgHom.toLinearMap_apply,word_read,kill _ q]
  exact span433.zero_mem

include pos

theorem retained {m : ℕ} (hm : m < width c) (r : Fin 64)
    (old : previous c ≤ span433) :
    (∑ i : Fin n, (if loc rev m i.val < 528
        then coeff r (pairIdx (loc rev m i.val)) else 0) • val cols i) ∈ span433 := by
  apply route span433 pos (fun j => image (word (raw c m j.val))) (val cols) (coeff r)
    (fun j => loc fwd m j.val) (fun i => loc rev m i.val) _ _ _ (old (rows c m r))
  · intro j h
    have v := classify chk hm j
    simp only [ite_eq_left h] at v
    rw [val,val_toFin pos h,v.2,v.1]
    exact ⟨rfl,rfl⟩
  · intro j h
    simpa only [ite_eq_right h] using classify chk hm j
  · intro i h
    have z := SymHidden.each (chk.backward m (Nat.zero_le _) hm) i.val i.isLt
    rw [val_pair h]
    simpa only [ite_eq_left h,beq_iff_eq] using z

theorem resolve (old : previous c ≤ span433) (i : Fin n) : val cols i ∈ span433 := by
  apply SymHidden.solve (u:=val cols) (wide_det chk.inverse) _ i
  intro t
  have h := Bool.and_eq_true_iff.mp (chk.selected t.val (Nat.zero_le _) t.isLt)
  let r : Fin 64 := ⟨equation s t.val,Nat.mod_lt _ (by decide)⟩
  have v := retained chk pos (of_decide_eq_true h.1) r old
  convert v using 1
  apply Finset.sum_congr rfl
  intro j _
  have z := beq_iff_eq.mp (SymHidden.each h.2 j.val j.isLt)
  change (SymHidden.read (SymHidden.row a t.val) j.val : k) • _ = _
  simp only [← z,actual]
  split_ifs with e
  · rw [coeff,SymBoundary.entry,val_pair e]
  rw [Nat.cast_zero]

theorem chosen {m : ℕ} (hm : m < width c) (old : previous c ≤ span433)
    (j : Fin 528) : image (word (raw c m j.val)) ∈ span433 := by
  have v := classify chk hm j
  split at v
  · rename_i h
    have u := resolve chk pos old (toFin pos (loc fwd m j.val))
    unfold val at u
    rw [val_toFin pos h] at u
    rw [v.2]
    exact u
  exact v

#print axioms chosen
end SP03.SymAffine.Third
end
