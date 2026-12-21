module
public import SP03.PlaneCount
public import SP03.PlaneDiagonal

/-! Dense independent data in the rank-two incidence, and propagation of closed bounds. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


def AllIn (W : Set (Coords m)) (u : Coords m) :=
  ∀ z : Centre (matrixOf u) 2, flat z.val ∈ W

theorem along_poly {P : ℂ → ComplexMat m} (h : PolyMat P) :
    Continuous (fun t => flat (P t)) := by
  apply continuous_pi
  intro i
  obtain ⟨q,e⟩ := h i.1 i.2
  simp only [flat,← e]
  exact q.continuous

theorem extend_closed {W : Set (Coords m)} (k : IsClosed W) (hm : 2 ≤ m)
    (V : Set (Coords m)) (o : IsOpen V)
    (b : ∀ u ∈ V, AlgebraicIndependent ℚ u → AllIn W u) :
    ∀ u ∈ V, AllIn W u := by
  intro u v z
  obtain ⟨H,a,_⟩ := witnesses m
  obtain ⟨e⟩ := centre_spec a 2
  let y := e.symm ⟨0,centre_positive hm⟩
  obtain ⟨P,Q,g,h,l,r,i,j,t⟩ :=
    centre_path y.property.1 z.property.1 (y.property.2.trans z.property.2.symm)
  have n : ∀ᶠ s in 𝓝 (1:ℂ), flat (P s) ∈ V :=
    ((along_poly g).tendsto _).eventually_mem (o.mem_nhds (by rwa [r,flat_matrix]))
  have w (i) : PolyFn fun t => flat (P t) i := g i.1 i.2
  by_contra ne
  have f : ∀ᶠ s in 𝓝 (1:ℂ), flat (Q s) ∉ W :=
    ((along_poly h).tendsto _).eventually_mem (k.isOpen_compl.mem_nhds (by rwa [j,Set.mem_compl_iff]))
  obtain ⟨s,p,l,q⟩ := ((dependent_countable w (by rwa [l])).dense_compl ℂ).inter_nhds_nonempty
    (n.and f)
  exact q (b _ l (not_not.mp p) ⟨Q s,(t s).1,(t s).2.trans y.property.2⟩)

theorem extend_near {W : Set (Coords m)} (k : IsClosed W) (hm : 2 ≤ m)
    {u₀ : Coords m} (h : ∀ᶠ u in 𝓝 u₀, AlgebraicIndependent ℚ u → AllIn W u) :
    ∀ᶠ u in 𝓝 u₀, AllIn W u := by
  obtain ⟨V,r,o,p⟩ := mem_nhds_iff.mp h
  filter_upwards [o.mem_nhds p] with u t
  exact extend_closed k hm V o (fun _ i => r i) u t

theorem whole {u : Coords m} {W : Set (Coords m)} {n : ℕ} (h : AllIn W u)
    (t : Nonempty (InRegion u W ≃ Fin n)) : Nonempty (Centre (matrixOf u) 2 ≃ Fin n) := by
  obtain ⟨e⟩ := t
  exact ⟨(Equiv.ofBijective (fun z : Centre (matrixOf u) 2 => (⟨z,h z⟩ : InRegion u W))
    ⟨fun _ _ eq => congrArg Subtype.val eq,fun z => ⟨z.val,rfl⟩⟩).trans e⟩

theorem no_room {u : Coords m} {W : Set (Coords m)} {n : ℕ}
    (k : Nonempty (Centre (matrixOf u) 2 ≃ Fin n)) (t : Nonempty (InRegion u W ≃ Fin n)) :
    AllIn W u := by
  obtain ⟨e⟩ := t
  obtain ⟨f⟩ := k
  let j (i : Fin n) := (e.symm i).val
  have b : Function.Injective j := Subtype.val_injective.comp e.symm.injective
  intro z
  obtain ⟨i,g⟩ := Finite.surjective_of_injective (f.injective.comp b) (f z)
  rw [← f.injective g]
  exact (e.symm i).property

end SP03.Series.Gauge.Plane
end

