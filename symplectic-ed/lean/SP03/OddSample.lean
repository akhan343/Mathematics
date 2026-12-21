module
public import SP03.OddNear
public import SP03.OddSmall

/-! The exact reduced fixed locus over every independent ten-entry datum. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open Series.Gauge.Plane.Pole Matching Triple.Census
namespace Split
variable {U : ComplexMat 4}

open Filter Topology

abbrev Vars := ↥Cut.support → ℂ
def param (x : Vars) : ComplexMat 4 :=
  of fun i j => if h : (i,j) ∈ Cut.support then x ⟨(i,j),h⟩ else 0

theorem off (x : Vars) (i j) (h : (i,j) ∉ Cut.support) : param x i j=0 := by
  simp [param,h]

theorem varies (x : Vars) : ContinuousAt param x := by
  apply matAt
  intro i j
  simp only [param,of_apply]
  by_cases h : (i,j) ∈ Cut.support
  · simp only [dite_eq_left h]; exact (continuous_apply _).continuousAt
  · simp only [dite_eq_right h]; exact continuousAt_const

theorem arbitrary {x : Vars} (h : AlgebraicIndependent ℚ x) : Sample Cut.support (param x) := by
  refine ⟨off x,?_⟩
  have w : (fun a : ↥Cut.support => flat (param x) a.val)=x := by
    funext i
    change param x i.val.1 i.val.2=x i
    simp [param,i.property]
  exact w.symm ▸ h

theorem exists_sample : ∃ V, Sample Cut.support V ∧ Found V := by
  obtain ⟨d,h,_,_⟩ := independent_on_open (P:=fun _ : Idx 4 → ℂ => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  let x : Vars := fun a => flat (diagonal d) a.val
  have z : param x=diagonal d := by
    ext i j
    by_cases e : (i,j) ∈ Cut.support
    · simp only [param,of_apply,dite_eq_left e]; rfl
    · rw [off _ _ _ e,diagonal_apply_ne d (show i ≠ j by rintro rfl; exact e (Cut.kept i))]
  have t : ∀ᶠ y in 𝓝 x, Found (param y) := by
    have k : Found (param x) := z.symm ▸ initial h
    exact ((varies x).eventually (near_list k)).mono fun y g => g (marked (off y))
  obtain ⟨y,u,v⟩ := independent_near x t
  exact ⟨_,arbitrary u,v⟩

theorem lower (a : Sample Cut.support U) : Found U := by
  obtain ⟨V,b,X,j,p⟩ := exists_sample
  obtain ⟨f,e⟩ := sample_agree b a
  refine ⟨fun i => f.mapMatrix (X i),fun i l h => j (Matrix.map_injective f.injective h),fun i => ?_⟩
  have t := map_simple f.toRingHom f.injective (p i).1
  rw [← e]
  refine ⟨t,fun k l => ?_⟩
  change f (X i (L k) (H l))=0 ∧ f (X i (H l) (L k))=0
  rw [((p i).2 k l).1,((p i).2 k l).2,map_zero]
  exact ⟨rfl,rfl⟩

theorem fixed (a : Sample Cut.support U) (h : aligned U) [Finite (Roots U)] :
    Nat.card (signs h).Fix=2176 ∧ ∀ i : (signs h).Fix, Simple U i.val.val := by
  obtain ⟨X,j,p⟩ := lower a
  let f (i) : (signs h).Fix := ⟨⟨X i,(p i).1.1⟩,(turn_iff _).mpr (p i).2⟩
  have inj : Function.Injective f := fun i l e => j (congrArg (fun v => v.val.val) e)
  have n : Nat.card (signs h).Fix=2176 :=
    le_antisymm (upper a h) (by simpa using Nat.card_le_card_of_injective _ inj)
  let e := Finite.equivFinOfCardEq (α:=(signs h).Fix) n
  have sur := Finite.surjective_of_injective (e.injective.comp inj)
  refine ⟨n,fun i => ?_⟩
  obtain ⟨k,b⟩ := sur (e i)
  rw [← e.injective b]
  exact (p k).1

end Split

end SP03.Odd
