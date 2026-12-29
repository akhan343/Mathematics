module
public import TR31.NodePromoteCheck
public import TR31.OrbitPromote
public import TR31.NodeCoordinate

/-! A coordinate subset of a tangent ball, or the complement of one, can
be promoted to a full tangent space. The standard shapes always qualify. -/

@[expose] public section
noncomputable section
namespace TR31.Node
open Binary Module
variable {p n : ℕ}

theorem stars_subset_tangent (hp : 0 < p) (n : ℕ) : stars p n ⊆ tangent p n := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at hj
  apply List.mem_cons.mpr
  cases j with
  | zero =>
    left
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or,Nat.testBit_two_pow,Nat.add_zero]
    unfold full
    rw [Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    omega
  | succ j =>
    right
    refine List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_map.mpr ⟨p-1,List.mem_reverse.mpr (List.mem_range.mpr (by omega)),?_⟩
    rw [show p-1+j.succ = p+j by omega]
    congr 1
    apply Nat.eq_of_testBit_eq
    intro i
    unfold full
    rw [Nat.testBit_xor,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
    by_cases h : p-1=i
    · simp [h,show i < p by omega]
    · simp [h]; omega

lemma fits.geometry {g : List ℕ} (h : fits p n g) (hp : 0 < p) (hn : p < n) :
    ∃ v : Fin p → Transfer.V n, LinearIndependent ℂ v ∧ masks p n g ≤ wedgeTangent ℂ v := by
  have hm {g g' : List ℕ} (hs : g ⊆ g') : masks p n g ≤ masks p n g' := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,I,hI,rfl⟩
    exact mem_masks (hs hx) hI
  rcases h with h|h
  · obtain ⟨v,hv,he⟩ := masks_tangent hp hn
    exact ⟨v,hv,(hm h).trans_eq he⟩
  have h' : g ⊆ Binary.complement n (tangent (n-p) n) := by
    rw [← complement_complement n g]
    exact List.map_subset _ h
  have ht := tangent_complement (p:=n-p) (n:=n) (by omega) (by omega)
  rw [Nat.sub_sub_self hn.le] at ht
  obtain ⟨v,hv,he⟩ := ht
  exact ⟨v,hv,(hm h').trans_eq he⟩

lemma fits_selected {u : Node} {k : ℕ} (hv : u.Valid) (ht : promoteCheck u k = true)
    {g : List ℕ} (hg : g ∈ u.shapes) (hd : k < finrank ℂ (masks u.a u.n g)) :
    fits u.a u.n g := by
  have hp := hv.1
  have hn := hv.2.1
  simp only [shapes,List.mem_append,List.mem_replicate] at hg
  rcases hg with ((((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩)|hg)
  · exact Or.inl (List.Subset.refl _)
  · exact Or.inl (stars_subset_tangent hp _)
  · right
    rw [faces,show ∀ b : List ℕ, Binary.complement u.n b.reverse =
      (Binary.complement u.n b).reverse from fun b => List.map_reverse]
    rw [complement_complement]
    intro x hx
    exact stars_subset_tangent (by omega) _ (List.mem_reverse.mp hx)
  · left
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact List.mem_cons_self
  obtain ⟨⟨b,j⟩,hb,hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨hj,rfl⟩ := List.mem_replicate.mp hg
  simp only [promoteCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ht
  have hh := ht.1.2 (g,j) hb
  have hl := (finrank_masks_le_card u.a u.n g).trans g.toFinset_card_le
  exact (hh.resolve_left hj).resolve_left (not_le.mpr (hd.trans_le hl))

#print axioms fits_selected
end TR31.Node
