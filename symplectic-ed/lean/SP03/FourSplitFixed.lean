module
public import SP03.FourSplitSigns

/-! Every nonidentity trace is determined by lower ranks, including in the nonreduced case. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

open Module Series.Gauge.Plane.Pole

def SameCut (g : Masks) (b : Label) := ∀ i j, bits g i ≠ bits g j ↔ b i ≠ b j
instance (g : Masks) (b : Label) : Decidable (SameCut g b) := by unfold SameCut; infer_instance

def rootEquiv (d : I₄ → ℂ) : Roots (diagonal d) ≃ Fiber d :=
  ⟨fun x => ⟨x.val,Asym.zero_iff.mpr x.property⟩,fun x => ⟨x.val,Asym.zero_iff.mp x.property⟩,
   fun _ => rfl,fun _ => rfl⟩

theorem fixed_iff {g : Masks} {b : Label} (e : SameCut g b) (X : M) :
    (op d g).act X=X ↔ locus b X := by
  rw [agrees]
  exact ⟨fun t i j a => t i j ((e _ _).mpr a),fun t i j a => t i j ((e _ _).mp a)⟩

def fixedEquiv {g : Masks} {b : Label} (e : SameCut g b) :
    (op d g).Fix ≃ {x : Fiber d // locus b x.val} :=
  ⟨fun x => ⟨rootEquiv d x.val,(fixed_iff e _).mp x.property⟩,
    fun x => ⟨(rootEquiv d).symm x.val,(fixed_iff e _).mpr x.property⟩,fun _ => rfl,fun _ => rfl⟩

abbrev A (d : I₄ → ℂ) := AlgebraAt (diagonal d)
theorem fixed_trace (f : Finite (Fiber d)) {g : Masks} {b : Label} (e : SameCut g b)
    (k : count d (locus b)=n ∧ ∀ x : Fiber d, locus b x.val → Good d x.val) :
    LinearMap.trace ℂ (A d) (op d g).flip.toLinearMap = (n : ℂ) := by
  let := finite_length f
  let := Finite.of_equiv _ (rootEquiv d).symm
  have u : Nat.card (op d g).Fix=n := (Nat.card_congr (fixedEquiv e)).trans k.1
  rw [← u]
  refine invol_trace _ fun i => ?_
  have x := k.2 (rootEquiv d i.val) ((fixed_iff e _).mp i.property)
  exact SP03.Odd.Split.regular x.1 x.2

end SP03.Triple.FourSplit
end
