module
public import SP03.PlanePath

/-! Bounds on a compact set reduce to finite diagonal points. No smoothness assumption on extra points. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


variable {d : Idx m → ℂ} {W K : Set (Coords m)}

/-- Each diagonal rank-two point lying in the region belongs to its interior. -/
theorem compact_region (a : AlgebraicIndependent ℚ d) :
    ∃ W : Set (Coords m), IsCompact W ∧
      (∀ z : Centre (diagonal d) 2, flat z.val ∈ W → flat z.val ∈ interior W) ∧
      ∀ᶠ u in 𝓝 (flat (diagonal d)), Nonempty (InRegion u W ≃ Fin (predicted m)) := by
  obtain ⟨X,R,s,t,h⟩ := neighborhoods (all_sheets a)
  refine ⟨regions R,isCompact_iUnion fun i => (s i).2.2.2,?_,h.mono fun _ => inside t⟩
  intro z b
  obtain ⟨i,l⟩ := Set.mem_iUnion.mp b
  have q := h.self_of_nhds i
  let y : Centre (diagonal d) 2 := ⟨X i,(s i).1.1,(s i).1.2.1⟩
  have k : R i ∈ 𝓝 (flat y.val) := (s i).2.2.1
  have e : z=y := q.unique l (mem_of_mem_nhds k)
  rw [e]
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset k (Set.subset_iUnion R i))

theorem tube (a : AlgebraicIndependent ℚ d) (k : IsCompact K)
    (v : ∀ z : Centre (diagonal d) 2, flat z.val ∈ interior W) :
    ∀ᶠ u in 𝓝 (flat (diagonal d)), AllIn K u → AllIn W u := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp k
  let P := {p : Coords m × K | candidate (matrixOf p.1) (matrixOf p.2.val) ∧
    p.2.val ∉ interior W}
  have closed : IsClosed P := by
    have r : Continuous (fun p : Coords m × K => p.2.val) :=
      continuous_subtypeVal.comp continuous_snd
    exact ((candidate_closed m).preimage
      ((c_matrix.comp continuous_fst).prodMk (c_matrix.comp r))).inter
        (isOpen_interior.isClosed_compl.preimage r)
  have n : flat (diagonal d) ∈ (Prod.fst '' P)ᶜ := by
    rintro ⟨⟨u,x⟩,⟨c,l⟩,e⟩
    change u=flat (diagonal d) at e
    subst u
    exact l (v ⟨matrixOf x.val,c.1,no_drop a c⟩)
  filter_upwards [(isClosedMap_fst_of_compactSpace P closed).isOpen_compl.mem_nhds n] with u g
  intro f z
  apply interior_subset
  by_contra bad
  exact g ⟨⟨u,⟨_,f z⟩⟩,⟨⟨z.property.1,z.property.2.le,
    residual_obstruction z.property.1 z.property.2⟩,bad⟩,rfl⟩

def OftenBounded (U : ComplexMat m) :=
  ∃ K : Set (Coords m), IsCompact K ∧
    ∃ᶠ u in 𝓝 (flat U), AlgebraicIndependent ℚ u ∧ AllIn K u
def BoundedNear (U : ComplexMat m) :=
  ∃ K : Set (Coords m), IsCompact K ∧ ∀ᶠ u in 𝓝 (flat U), AllIn K u
def ExactAt (U : ComplexMat m) :=
  Nonempty (Centre U 2 ≃ Fin (predicted m))

theorem BoundedNear.often (s : BoundedNear U) : OftenBounded U := by
  obtain ⟨K,k,l⟩ := s
  refine ⟨K,k,?_⟩
  intro h
  obtain ⟨u,a,t,b⟩ := independent_near _ (l.and h)
  exact b ⟨a,t⟩

theorem compact_upper (a : AlgebraicIndependent ℚ d) (b : ExactAt (diagonal d))
    (s : OftenBounded (diagonal d)) : centreCount m 2=predicted m := by
  obtain ⟨W,_,q,p⟩ := compact_region a
  have i := no_room (u:=flat (diagonal d)) b p.self_of_nhds
  obtain ⟨K,k,l⟩ := s
  have h := tube a k (W:=W) fun z => q z (i z)
  obtain ⟨u,⟨t,j⟩,f,g⟩ := (l.and_eventually (h.and p)).exists
  obtain ⟨e⟩ := whole (f j) g
  exact (centre_card (U:=matrixOf u) t 2).symm.trans ((Nat.card_congr e).trans (Nat.card_fin _))

theorem necessary (a : AlgebraicIndependent ℚ d) (hm : 2 ≤ m)
    (e : centreCount m 2=predicted m) :
    BoundedNear (diagonal d) ∧ ∀ᶠ u in 𝓝 (flat (diagonal d)), ExactAt (matrixOf u) := by
  obtain ⟨W,k,_,p⟩ := compact_region a
  have t : ∀ᶠ u in 𝓝 (flat (diagonal d)), AlgebraicIndependent ℚ u → AllIn W u := by
    filter_upwards [p] with u b a
    exact no_room (by rw [← e]; exact centre_spec (U:=matrixOf u) a 2) b
  have v := extend_near k.isClosed hm t
  exact ⟨⟨W,k,v⟩,(v.and p).mono fun _ f => whole f.1 f.2⟩

theorem diagonal_criterion (a : AlgebraicIndependent ℚ d) (hm : 2 ≤ m) :
    centreCount m 2=predicted m ↔ ExactAt (diagonal d) ∧ OftenBounded (diagonal d) := by
  refine ⟨fun e => ?_,fun h => compact_upper a h.1 h.2⟩
  obtain ⟨v,t⟩ := necessary a hm e
  exact ⟨t.self_of_nhds,v.often⟩

theorem four_criterion {d : Idx 4 → ℂ} (a : AlgebraicIndependent ℚ d) :
    centreCount 4 2=520 ↔ Nonempty (Centre (diagonal d) 2 ≃ Fin 520) ∧
      OftenBounded (diagonal d) := diagonal_criterion a (by decide)

end SP03.Series.Gauge.Plane
end

