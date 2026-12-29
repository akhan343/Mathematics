module
public import TR31.FourBlockMasks
public import TR31.NodePromote
public import TR31.NodePrefix

/-! Close the right children and the possible terminal left child without
enumerating the masks of any of the moving spaces. -/

@[expose] public section
namespace TR31.FourBlock
variable {n y w b z t h : ℕ} {s : State}

lemma arithmetic_prefix {u : Node} (hv : u.Valid)
    (ht : threshold u.a u.n u.sizes = true) : u.Independent :=
  Node.prefix hv ht

lemma arithmetic_promote {u : Node} {k : ℕ}
    (hs : ∀ j, secantDim u.a u.n j = expectedDim u.a u.n j) (hv : u.Valid)
    (he : ∀ g ∈ u.extra, g.2 = 0 ∨ g.1.length ≤ k ∨ Node.fits u.a u.n g.1)
    (ht : promote u.a u.n k u.sizes = true) : u.Independent := by
  apply Node.promote hs hv (k:=k)
  simp only [promote,Bool.and_eq_true] at ht
  simp only [Node.promoteCheck,Bool.and_eq_true]
  refine ⟨⟨ht.1,?_⟩,ht.2⟩
  simpa only [List.all_eq_true,decide_eq_true_eq] using he

theorem close (hs : ∀ j, secantDim 4 s.n j = expectedDim 4 s.n j)
    (hc : lCheck s = true) : (L s).Independent := by
  simp only [lCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  have hv := valid_L (s:=s) (by have := hc.1; omega)
  rw [← sizes_L] at hc
  rcases hc.2 with ⟨hh,hp⟩|hp
  · exact arithmetic_promote hs hv (by simp [L,Node.addRun,hh]) hp
  exact arithmetic_prefix hv hp

theorem right (hs : ∀ n j, 12 ≤ n → secantDim 3 n j = expectedDim 3 n j)
    (hc : rCheck n y w b z t h = true) : (R n y w b z t h).Independent := by
  simp only [rCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
  have hn := hc.1
  have hv : (R n y w b z t h).Valid := valid_R (by omega)
  rw [← sizes_R] at hc
  rcases hc.2 with hp|hp
  · apply arithmetic_promote (fun j => hs n j hn) hv _ hp
    intro a ha
    have he : (a = (Y,h) ∧ h ≠ 0) ∨ a = (Node.pair 3 n,t) := by
      by_cases hh : h = 0 <;> by_cases ht : t = 0 <;>
        simp [R,Node.addRun,hh,ht] at ha <;> tauto
    rcases he with ⟨rfl,hne⟩|rfl
    · right; left; rw [ite_eq_right hne]; exact le_rfl
    · exact Or.inr (Or.inr (Or.inl (pair_subset n)))
  exact arithmetic_prefix hv hp

#print axioms close
#print axioms right
end TR31.FourBlock
