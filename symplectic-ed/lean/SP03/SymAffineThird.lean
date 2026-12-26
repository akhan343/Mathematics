module
public import SP03.SymAffineStage
public import SP03.SymAffinePairs
public import SP03.SymAffineTriples
public import SP03.SymAffineBound

/-! The 433 retained words span the actual filtered affine image in degree
three, using the two checked minors and the affine degree-one correction. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber
open _root_.SP03.SymmetricCut.Compressed.Pencil
open Module
set_option maxRecDepth 8000

theorem third_cover : sector 3 ≤ listSpan k (image ∘ three) :=
  Third.third Third.Triples.ok (Third.second Third.Pairs.ok)

theorem third_equal : sector 3 = listSpan k (image ∘ three) := by
  apply le_antisymm third_cover
  apply list_le
  intro i
  have h := F_mono q (decode_length 3 (Third.keptCode i.val)) (prod_in q (Third.kept i.val))
  exact ⟨_,h,congrArg π (word_read (Third.kept i.val)).symm⟩

theorem third_bound : finrank k (sector 3) ≤ 433 := by
  rw [third_equal]
  exact list_card k (image ∘ three)

#print axioms third_equal
#print axioms third_bound
end SP03.SymAffine
end
