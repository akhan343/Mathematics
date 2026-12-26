module
public import SP03.SymmetricCutLength

/-! Exactly 2,176 simple points are fixed by the isolated pair sign in the symmetric family. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
open PrimeFiber PrimeLift
set_option maxHeartbeats 2000000

open Odd.Split Filter Topology Module
variable {x : Params}

theorem is_aligned (x : Params) : aligned (data x) := by
  have u : ∀ i j, slot (L i) (H j)=none ∧ slot (H j) (L i)=none := by decide +kernel
  intro i j
  simp [data,(u i j).1,(u i j).2]

theorem found (a : AlgebraicIndependent ℚ x) : Found (data x) := by
  obtain ⟨d,h,_,_⟩ := independent_on_open (P:=fun _ : I → ℂ => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  have cv : ContinuousAt (fun y : Params => data y) (base d) := by
    apply Matching.matAt
    intro i j
    simp only [data, of_apply]
    cases slot i j
    · exact continuousAt_const
    · exact (continuous_apply _).continuousAt
  have t : ∀ᶠ y in 𝓝 (base d), Found (data y) := by
    have k : Found (data (base d)) := by rw [at_base]; exact initial h
    exact (cv.eventually (near_list k)).mono fun y g => g (is_aligned y)
  obtain ⟨y,u,X,j,p⟩ := independent_near _ t
  obtain ⟨f,e⟩ := conjugate u a
  have g : f.toRingHom.mapMatrix (data y) = data x :=
    (map_data _ y).trans (congrArg data (funext e))
  refine ⟨fun i => f.mapMatrix (X i),fun i l h => j (Matrix.map_injective f.injective h),fun i => ?_⟩
  have r := map_simple f.toRingHom f.injective (p i).1
  rw [g] at r
  refine ⟨r,fun k l => ?_⟩
  change f (X i (L k) (H l))=0 ∧ f (X i (H l) (L k))=0
  rw [((p i).2 k l).1,((p i).2 k l).2,map_zero]
  exact ⟨rfl,rfl⟩

theorem finite_roots (a : AlgebraicIndependent ℚ x) : Finite (Roots (data x)) := by
  let := finite_fiber a
  let f (Y : Roots (data x)) : Sol (data x) := ⟨Y.val,Triple.Asym.zero_iff.mpr Y.property⟩
  exact Finite.of_injective f fun _ _ t => Subtype.ext (congrArg (fun Y : Sol (data x) => Y.val) t)

theorem block_size {m : ℕ} {V : ComplexMat m} (f : Finite (Sol V)) :
    Nat.card (Sol V) ≤ edDegree m := by
  let := finite_length f
  let e := (Finite.equivFin (Sol V)).symm
  exact (Triple.Census.interpolation_bound (fun i => (e i).val)
    (Subtype.val_injective.comp e.injective) (fun i => (e i).property)).trans (length_le_degree f)

abbrev sign (x : Params) := signs (is_aligned x)

theorem fixed_upper (a : AlgebraicIndependent ℚ x) : Nat.card (sign x).Fix ≤ 2176 := by
  let U := data x
  let := finite_fiber a
  have h : aligned U := is_aligned x
  have g (i : (sign x).Fix) : aligned i.val.val := (turn_iff _).mp i.property
  have k (i : (sign x).Fix) := separate h (g i) (Triple.Asym.zero_iff.mpr i.val.property)
  let T := Sol (Odd.Split.first U) × Sol (tail U)
  let f (i : (sign x).Fix) : T := (⟨_,(k i).1⟩,⟨_,(k i).2⟩)
  have inj : Function.Injective f := by
    intro i j e
    apply Subtype.ext; apply Subtype.ext
    rw [← join_parts (g i),← join_parts (g j)]
    exact congrArg (fun z : T => glue z.1.val z.2.val) e
  let join (z : T) : Sol (data x) :=
    ⟨glue z.1.val z.2.val,by
      have v : critical (glue (Odd.Split.first U) (tail U)) (glue z.1.val z.2.val) :=
        placed_critical.mpr (block_critical z.1.property z.2.property)
      rw [join_parts h] at v
      exact v⟩
  have fj : Function.Injective join := by
    intro i j e
    obtain ⟨l,r⟩ := block_inj.mp ((Matching.place perm).injective (congrArg Subtype.val e))
    exact Prod.ext (Subtype.ext l) (Subtype.ext r)
  let := Finite.of_injective join fj
  obtain ⟨X,_,p⟩ := found a
  have j : (sign x).Fix := ⟨⟨X 0,(p 0).1.1⟩,(turn_iff _).mpr (p 0).2⟩
  have l := block_size (Finite.of_injective (fun y => (y,(f j).2) : Sol (Odd.Split.first U) → T)
    (fun _ _ e => congrArg Prod.fst e))
  have r := block_size (Finite.of_injective (fun y => ((f j).1,y) : Sol (tail U) → T)
    (fun _ _ e => congrArg Prod.snd e))
  apply (Nat.card_le_card_of_injective f inj).trans
  unfold T
  rw [Nat.card_prod]
  simpa only [rank_one_degree,Triple.Triangle.ed_three] using Nat.mul_le_mul l r

theorem fixed (a : AlgebraicIndependent ℚ x) :
    Nat.card (sign x).Fix=2176 ∧ ∀ i : (sign x).Fix, Simple (data x) i.val.val := by
  let := finite_roots a
  obtain ⟨X,j,p⟩ := found a
  let f (i) : (sign x).Fix := ⟨⟨X i,(p i).1.1⟩,(turn_iff _).mpr (p i).2⟩
  have inj : Function.Injective f := fun i l e => j (congrArg (fun v => v.val.val) e)
  have n : Nat.card (sign x).Fix=2176 :=
    le_antisymm (fixed_upper a) (by simpa using Nat.card_le_card_of_injective _ inj)
  let e := Finite.equivFinOfCardEq (α:=(sign x).Fix) n
  have sur := Finite.surjective_of_injective (e.injective.comp inj)
  refine ⟨n,fun i => ?_⟩
  obtain ⟨k,b⟩ := sur (e i)
  rw [← e.injective b]
  exact (p k).1

theorem degree (a : AlgebraicIndependent ℚ x) :
    edDegree 4 = 2176 + 2 * finrank ℂ (sign x).odd := by
  let := finite_roots a
  obtain ⟨r,v⟩ := length a
  let := r
  obtain ⟨n,g⟩ := fixed a
  rw [← v,(sign x).length g,n]

#print axioms degree

end SP03.SymmetricCut
end
