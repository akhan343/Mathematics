module
public import SP03.SymAffineTransfer

/-! The degree-two and degree-three projected pieces from the two
independently verifiable graded minors. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.Third
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber
open _root_.SP03.SymmetricCut.Compressed.Pencil
open Module
set_option maxHeartbeats 2000000

theorem unit_letters : previous false ≤ span433 := by
  apply sector_le 1
  intro l _ hl j
  rcases l with _|⟨a,_|⟨b,l⟩⟩
  · exact ((by decide : jointWord [] ≠ true) j).elim
  · have known : ∀ a : Var, jointWord [a] = true → a=31 ∨ a=23 ∨ a=15 := by decide +kernel
    rcases known a j with rfl|rfl|rfl
    · rw [show [(31 : Var)] = kept 430 by decide +kernel]
      exact kept_in (by decide)
    · rw [show [(23 : Var)] = kept 431 by decide +kernel]
      exact kept_in (by decide)
    rw [show [(15 : Var)] = kept 432 by decide +kernel]
    exact kept_in (by decide)
  simp at hl

theorem at_pair (a b : Var) (ab : a ≤ b) :
    SymBoundary.pair SymBoundary.Tables.cols
      (pairIdx (SymBoundary.pos SymBoundary.Tables.idx a b).val) = (a,b) := by
  rw [show pairIdx (SymBoundary.pos SymBoundary.Tables.idx a b).val =
       SymBoundary.pos SymBoundary.Tables.idx a b from Fin.ext (val_pair (SymBoundary.pos SymBoundary.Tables.idx a b).isLt)]
  exact SymBoundary.pair_pos SymBoundary.Tables.shape_ok a b ab

theorem short {d : ℕ} {l : List Var} (h : Residue.sector Marked.chart two d ≤ span433)
    (e : l.length ≤ d) : image (word l) ∈ span433 := by
  apply h
  exact ⟨_,F_mono q e (prod_in q l),congrArg π (word_read l).symm⟩

variable {cols fwd rev s a b : Array ℕ}

theorem second (ok : Checked false 9 cols fwd rev s a b) : previous true ≤ span433 := by
  apply sector_le 2
  intro l u hl _
  by_cases small : l.length ≤ 1
  · exact short (d:=1) unit_letters small
  rcases l with _|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩
  · simp at small
  · simp at small
  · have xy : x ≤ y := (List.pairwise_cons.mp u).1 y (by simp)
    have h := chosen ok (by decide) (show 0 < width false by decide)
      unit_letters (SymBoundary.pos SymBoundary.Tables.idx x y)
    simpa only [raw,at_pair _ _ xy,Bool.false_eq_true,ite_false] using h
  simp at hl

theorem third (ok : Checked true 342 cols fwd rev s a b) (h : previous true ≤ span433) :
    Residue.sector Marked.chart two 3 ≤ span433 := by
  apply sector_le 3
  intro l u hl _
  by_cases small : l.length ≤ 2
  · exact short (d:=2) h small
  rcases l with _|⟨x,_|⟨y,_|⟨z,_|⟨w,l⟩⟩⟩⟩
  · simp at small
  · simp at small
  · simp at small
  · have xy : x ≤ y := (List.pairwise_cons.mp u).1 y (by simp)
    have yz : y ≤ z := (List.pairwise_cons.mp (List.pairwise_cons.mp u).2).1 z (by simp)
    have v := chosen ok (by decide) (show x.val < width true from x.isLt)
      h (SymBoundary.pos SymBoundary.Tables.idx y z)
    have e : letterNum x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
    simpa only [raw,at_pair _ _ yz,e,ite_eq_left xy,ite_true] using v
  simp at hl
  omega

#print axioms third
end SP03.SymAffine.Third
end
