module
public import FR11.ObstructionCover

/-!
For continuously labelled finite fibers over compact parameter spaces, a
closed separation condition makes the space of distinct labels a cover.
No regularity assumption on the multiplicities of the polynomial roots
enters the argument.
-/

@[expose] public section
noncomputable section
open scoped Topology
open Topology

namespace FR11.ProductCover

structure Sheets (D ι W : Type) [TopologicalSpace D] [TopologicalSpace W] where
  base : D → S
  code : D → ι → W
  hbase : Continuous base
  onto : Function.Surjective base
  hcode : ∀ i, Continuous (fun d => code d i)
  transfer : ∀ d d', base d = base d' → ∀ i, ∃ j, code d i = code d' j
  apart : ∀ i j, IsClosed {d | code d i ≠ code d j}

namespace Sheets
variable {D ι W : Type} [TopologicalSpace D] [TopologicalSpace W]
  (A : Sheets D ι W)

abbrev Space := {v : S × W | ∃ d i, v = (A.base d, A.code d i)}
def point (d : D) (i : ι) : A.Space := ⟨_, d, i, rfl⟩
def q (x : A.Space) : S := x.val.1

theorem point_cont (i : ι) : Continuous (fun d => A.point d i) :=
  (A.hbase.prodMk (A.hcode i)).subtype_mk _

theorem rep (x : A.Space) (d : D) (h : A.q x = A.base d) :
    ∃ i, x = A.point d i := by
  rcases x with ⟨_,d',j,rfl⟩
  obtain ⟨i,e⟩ := A.transfer d' d h j
  exact ⟨i, Subtype.ext (Prod.ext h e)⟩

variable [CompactSpace D] [Finite ι]

theorem compact : CompactSpace A.Space := by
  apply isCompact_iff_compactSpace.mp
  have h : {v : S × W | ∃ d i, v = (A.base d, A.code d i)} =
      ⋃ i, Set.range (fun d => (A.base d, A.code d i)) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_range]
    exact ⟨fun ⟨d,i,h⟩ => ⟨i,d,h.symm⟩, fun ⟨i,d,h⟩ => ⟨d,i,h.symm⟩⟩
  unfold Space
  rw [h]
  exact isCompact_iUnion (fun i => isCompact_range (A.hbase.prodMk (A.hcode i)))

omit [CompactSpace D] [Finite ι] in
theorem q_cont : Continuous A.q := continuous_subtypeVal.fst

omit [Finite ι] in
theorem q_open : IsOpenMap A.q := by
  intro U hU
  rw [← isClosed_compl_iff]
  have aux : (A.q '' U)ᶜ = A.base '' (⋂ i, (fun d => A.point d i) ⁻¹' Uᶜ) := by
    ext x
    obtain ⟨d,rfl⟩ := A.onto x
    constructor
    · intro h
      exact ⟨d, Set.mem_iInter.mpr fun i h' => h ⟨A.point d i, h', rfl⟩, rfl⟩
    · rintro ⟨d',hd',e⟩ ⟨y,hy,ey⟩
      obtain ⟨i,rfl⟩ := A.rep y d' (ey.trans e.symm)
      exact Set.mem_iInter.mp hd' i hy
  rw [aux]
  exact A.hbase.isClosedMap _ (isClosed_iInter fun i =>
    hU.isClosed_compl.preimage (A.point_cont i))

variable [T2Space W]

def pairs : Set (A.Space × A.Space) := {p | A.q p.1 = A.q p.2 ∧ p.1 ≠ p.2}

theorem pairs_closed : IsClosed A.pairs := by
  have aux : A.pairs = ⋃ i, ⋃ j,
      (fun d => (A.point d i, A.point d j)) '' {d | A.code d i ≠ A.code d j} := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨e,h⟩
      obtain ⟨d,hd⟩ := A.onto (A.q x)
      obtain ⟨i,rfl⟩ := A.rep x d hd.symm
      obtain ⟨j,rfl⟩ := A.rep y d (e.symm.trans hd.symm)
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j,
        d, fun he => h (Subtype.ext (Prod.ext rfl he)), rfl⟩⟩
    · simp only [Set.mem_iUnion, Set.mem_image]
      rintro ⟨i,j,d,h,e⟩
      rw [← e]
      exact ⟨rfl, fun he => h (congrArg (fun v : A.Space => v.val.2) he)⟩
  rw [aux]
  exact isClosed_iUnion_of_finite (fun i => isClosed_iUnion_of_finite fun j =>
    ((A.apart i j).isCompact.image ((A.point_cont i).prodMk (A.point_cont j))).isClosed)

theorem cover : IsCoveringMap A.q := by
  let : CompactSpace A.Space := A.compact
  rw [← isLocalHomeomorph_iff_isCoveringMap, isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  have hx : (x,x) ∈ A.pairsᶜ := fun h => h.2 rfl
  obtain ⟨U,V,hU,hxU,hV,hxV,h⟩ :=
    mem_nhds_prod_iff'.mp (A.pairs_closed.isOpen_compl.mem_nhds hx)
  refine ⟨U ∩ V, (hU.inter hV).mem_nhds ⟨hxU,hxV⟩,
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (A.q_cont.comp continuous_subtypeVal) ?_ (A.q_open.domRestrict (hU.inter hV))⟩
  intro y z e
  apply Subtype.ext
  by_contra hne
  exact h (show (y.val,z.val) ∈ U ×ˢ V from ⟨y.property.1,z.property.2⟩) ⟨e,hne⟩

variable [Nonempty ι]

theorem choice : ∃ f : S → W, Continuous f ∧ (∀ d, ∃ i, A.code d i = f (A.base d)) ∧
    ∀ i, IsOpen {d | A.code d i = f (A.base d)} := by
  have hs : Function.Surjective A.q := by
    intro x
    obtain ⟨d,rfl⟩ := A.onto x
    exact ⟨A.point d (Classical.arbitrary ι),rfl⟩
  obtain ⟨s,hc,he⟩ := sphere_section A.cover hs
  refine ⟨fun x => (s x).val.2, hc.subtypeVal.snd, ?_, ?_⟩
  · intro d
    obtain ⟨i,h⟩ := A.rep (s (A.base d)) d (he _)
    exact ⟨i, congrArg (fun v : A.Space => v.val.2) h.symm⟩
  · intro i
    have aux : {d | A.code d i = (s (A.base d)).val.2} =
        (fun d => (s (A.base d),A.point d i)) ⁻¹' A.pairsᶜ := by
      ext d
      constructor
      · exact fun h h' => h'.2 (Subtype.ext (Prod.ext (he _) (Eq.symm h)))
      · intro h
        by_contra hne
        exact h ⟨he _, fun e => hne (congrArg (fun v : A.Space => v.val.2) e.symm)⟩
    rw [aux]
    exact A.pairs_closed.isOpen_compl.preimage ((hc.comp A.hbase).prodMk (A.point_cont i))

end Sheets
end FR11.ProductCover
