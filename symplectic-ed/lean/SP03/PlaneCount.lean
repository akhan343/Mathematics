module
public import SP03.PlaneSheets

/-! Exact neighbourhood counts, including the number of points outside the listed charts. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


variable {c : ℕ} {u : Coords m} {W : Fin c → Set (Coords m)}
def regions (W : Fin c → Set (Coords m)) := ⋃ i, W i

theorem inside (d : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (h : ∀ i, ∃! z : Centre (matrixOf u) 2, flat z.val ∈ W i) :
    Nonempty (InRegion u (regions W) ≃ Fin c) := by
  choose z v t using fun i => show ∃ z : Centre (matrixOf u) 2, flat z.val ∈ W i ∧ ∀ y : Centre (matrixOf u) 2, flat y.val ∈ W i → y=z from h i
  let f (i : Fin c) : InRegion u (regions W) := ⟨z i,Set.mem_iUnion.mpr ⟨i,v i⟩⟩
  have inj : Function.Injective f := by
    intro i j e
    have eq : z i=z j := congrArg Subtype.val e
    by_contra a
    exact Set.disjoint_left.mp (d i j a) (v i) (by rw [eq]; exact v j)
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨i,b⟩ := Set.mem_iUnion.mp y.property
    exact ⟨i,Subtype.ext (t i _ b).symm⟩
  exact ⟨(Equiv.ofBijective f ⟨inj,sur⟩).symm⟩

theorem remainder {W : Set (Coords m)} (a : AlgebraicIndependent ℚ u)
    (b : Nonempty (InRegion u W ≃ Fin c)) :
    Nonempty (Outside u W ≃ Fin (centreCount m 2-c)) := by
  classical
  obtain ⟨e⟩ := centre_spec (U:=matrixOf u) a 2
  let := Fintype.ofEquiv _ e.symm
  let p := fun y : Centre (matrixOf u) 2 => flat y.val ∈ W
  obtain ⟨i⟩ := b
  change Subtype p ≃ Fin c at i
  have k : Fintype.card (Subtype p) = c := (Fintype.card_congr i).trans (Fintype.card_fin _)
  have v : Fintype.card (Centre (matrixOf u) 2)=centreCount m 2 :=
    (Fintype.card_congr e).trans (Fintype.card_fin _)
  exact ⟨Fintype.equivFinOfCardEq (α:={y // ¬p y}) (by rw [Fintype.card_subtype_compl,k,v])⟩

/-- A union of disjoint neighbourhoods of the listed matrices contains
precisely the predicted number of rank-two centres, even before genericity. -/
theorem exact_regions {d : Idx m → ℂ} (a : AlgebraicIndependent ℚ d) :
    ∃ W : Set (Coords m), ∀ᶠ u in 𝓝 (flat (diagonal d)),
      Nonempty (InRegion u W ≃ Fin (predicted m)) ∧
      (AlgebraicIndependent ℚ u → Nonempty (Outside u W ≃ Fin (centreCount m 2-predicted m))) := by
  obtain ⟨_,W,_,t,c⟩ := neighborhoods (all_sheets a)
  refine ⟨regions W,?_⟩
  filter_upwards [c] with u b
  exact ⟨inside t b,fun h => remainder h (inside t b)⟩

theorem four_regions {d : Idx 4 → ℂ} (a : AlgebraicIndependent ℚ d) :
    ∃ W : Set (Coords 4), ∀ᶠ u in 𝓝 (flat (diagonal d)),
      Nonempty (InRegion u W ≃ Fin 520) ∧
      (AlgebraicIndependent ℚ u → Nonempty (Outside u W ≃ Fin (centreCount 4 2-520))) :=
  exact_regions a

end SP03.Series.Gauge.Plane
end

