module
public import SP03.SymAffineHighSteps

/-! Connect the smaller high degree lists to the checked closing matrices.
The fourth-degree span is the only earlier-stage input. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.High
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber
open _root_.SP03.SymmetricCut.Compressed.Pencil
open Module
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

abbrev Slots := Fin 3423 ⊕ ((i : Fin 11) × Fin (count5 i))

theorem card : Fintype.card Slots = 5670 := by
  simp only [Slots,Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma,counts.1]

def candidates : Slots → Alg
  | .inl j => image (low j)
  | .inr ⟨i,j⟩ => g i * image (four ⟨j.val % 1854, by omega⟩)

/-- Before any quintic rows are reduced, there are at most 5670 classes
through degree five as soon as the quartic spanning statement is known. -/
theorem five_prior (old : sector 4 ≤ listSpan k (image ∘ four)) :
    finrank k U₅ ≤ 5670 := by
  let W := Submodule.span k (Set.range candidates)
  have h : U₅ ≤ W := by
    apply five_into old
    · exact list_le fun j => Submodule.subset_span ⟨.inl j,rfl⟩
    intro i j hj
    refine Submodule.subset_span ⟨.inr ⟨i,⟨j.val,hj⟩⟩,?_⟩
    simp [candidates,Nat.mod_eq_of_lt j.isLt]
  let : Module.Finite k W :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  exact (Submodule.finrank_mono h).trans ((finrank_range_le_card (R:=k) candidates).trans card.le)

theorem dim_bound (s : U₅ ≤ lowSpace) : finrank k U₅ ≤ 3423 := by
  let : Module.Finite k lowSpace := list_finite k (image ∘ low)
  exact (Submodule.finrank_mono s).trans (list_card k (image ∘ low))

structure Last : Prop where
  xu : Products 0 u First.table
  yu : Products 1 u (SymHidden.padded 220 Data.yu)
  xv : Products 0 v (under Data.xv)
  yv : Products 1 v (under Data.yv)

def finish (b : step g U₅ ≤ highSpace) (c : Last) : Inputs Marked.chart := by
  have r : Raw (m:=211) (n:=9) U₅ (g 0) (g 1) (image ∘ high) (image ∘ u) (image ∘ v)
      First.table (SymHidden.padded 220 Data.yu) (under Data.xv) (under Data.yv) :=
    ⟨SymAffine.fifth Words.u,SymAffine.fifth Words.v,product_image c.xu,product_image c.yu,
      product_image c.xv,product_image c.yv⟩
  let e := Data.corrections
  exact close r b 0 1 rfl rfl short e.x e.y e.t e.z

structure Checks : Prop extends Last where
  fifth : Fifth
  sixth : Sixth

theorem base (old : sector 4 ≤ listSpan k (image ∘ four)) (c : Checks) :
    finrank k U₅ ≤ 3423 := dim_bound (five old c.fifth)

def inputs (old : sector 4 ≤ listSpan k (image ∘ four)) (c : Checks) :
    Inputs Marked.chart := finish (six (five old c.fifth) c.sixth) c.toLast

theorem rank (old : sector 4 ≤ listSpan k (image ∘ four)) (c : Checks) :
    Place.RankAtMost (data sample) 3652 := residue_bound (base old c) (inputs old c)

#print axioms five_prior
#print axioms base
#print axioms inputs
#print axioms rank
end SP03.SymAffine.High
end
