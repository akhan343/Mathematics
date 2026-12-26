module
public import SP03.SymAffineHighSteps
public import SP03.SymAffineNextResult

/-! A sharp upper bound in degree five certifies all the preceding
dimensions. The tails of the spanning lists lie in lower degree,
so any earlier strict inequality would propagate to degree five. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber Module
open _root_.SP03.SymmetricCut.Compressed.Pencil
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

private theorem grow {n r d e : ℕ} (h : r ≤ n) (w : Fin n → Alg)
    (span : sector d ≤ listSpan k w)
    (prior : ∀ j, r ≤ j.val → w j ∈ sector e) :
    finrank k (sector d) ≤ finrank k (sector e) + r := by
  let a : Fin r → Alg := fun j => w (Fin.castLE h j)
  let := list_finite k a
  have inc : sector d ≤ sector e ⊔ listSpan k a := by
    apply span.trans
    apply list_le
    intro j
    by_cases t : r ≤ j.val
    · exact Submodule.mem_sup_left (prior j t)
    exact Submodule.mem_sup_right (in_list k a ⟨j.val,by omega⟩)
  exact (Submodule.finrank_mono inc).trans <|
    (Nat.le_add_right _ _).trans <|
      ((sector e).finrank_sup_add_finrank_inf_eq (listSpan k a)).le.trans
        (Nat.add_le_add_left (list_card k a) _)

theorem zero_piece : sector 0 = ⊥ := by
  apply bot_unique
  apply sector_le 0
  rintro (_|⟨i,l⟩) _ h u
  · exact ((by decide : jointWord [] ≠ true) u).elim
  simp at h

theorem linear_bound : finrank k (sector 1) ≤ 3 := by
  let w : Fin 3 → Alg := fun i => image (three ⟨430+i.val, by omega⟩)
  let := list_finite k w
  suffices sector 1 ≤ listSpan k w from
    (Submodule.finrank_mono this).trans (list_card k w)
  apply sector_le 1
  intro l _ hl j
  rcases l with _|⟨a,_|⟨b,l⟩⟩
  · exact ((by decide : jointWord [] ≠ true) j).elim
  · have known : ∀ a : Var, jointWord [a] = true → a=31 ∨ a=23 ∨ a=15 := by decide +kernel
    rcases known a j with rfl|rfl|rfl
    · rw [show [(31 : Var)] = Third.kept 430 by decide +kernel]
      exact in_list k w 0
    · rw [show [(23 : Var)] = Third.kept 431 by decide +kernel]
      exact in_list k w 1
    rw [show [(15 : Var)] = Third.kept 432 by decide +kernel]
    exact in_list k w 2
  simp at hl

private theorem small (e r : ℕ)
    (h : ∀ i : Fin 433, r ≤ i.val → (Third.kept i.val).length ≤ e) :
    ∀ j : Fin 433, r ≤ j.val → (image ∘ three) j ∈ sector e := by
  intro j t
  exact ⟨_,F_mono q (h j t) (prod_in q (Third.kept j.val)),
    congrArg π (word_read _).symm⟩

theorem sharp_initial (cover : U₅ ≤ High.lowSpace) (sharp : finrank k U₅ = 3423) :
    finrank k (sector 0) = 0 ∧ finrank k (sector 1) = 3 ∧ finrank k (sector 2) = 54 ∧
    finrank k (sector 3) = 433 ∧ finrank k (sector 4) = 1854 := by
  have a := grow (d:=5) (r:=1569) (by decide) (image ∘ low) cover High.low_prior
  have b := grow (r:=1421) (by decide) (image ∘ four) Next.fourth High.four_prior
  have c := grow (r:=379) (by decide) (image ∘ three) third_cover
    (small 2 379 (by decide +kernel))
  have d := grow (r:=430) (by decide) (image ∘ three) third_cover
    (small 1 430 (by decide +kernel))
  change finrank k (sector 5) = 3423 at sharp
  have := linear_bound
  have := seed_bound
  have := third_bound
  have := Next.fourth_bound
  rw [zero_piece,finrank_bot]
  omega

#print axioms sharp_initial
end SP03.SymAffine
end
