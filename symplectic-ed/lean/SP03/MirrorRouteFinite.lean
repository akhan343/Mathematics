module
public import SP03.MirrorRoutePole

/-! Finiteness of the entire mirror-fixed fiber. -/
@[expose] public section
noncomputable section
namespace SP03.Series.MirrorRoute
open JointBridge Gauge.Plane.Pole.Cut.Verify.Mirror
open Matrix Gauge.Plane.Pole
variable {d : Idx 4 → ℂ}

abbrev MirrorFiber (d : Idx 4 → ℂ) :=
  {X // critical (diagonal d) X ∧ Triple.mirror X=X}

theorem mirror_finite (a : AlgebraicIndependent ℚ d) : Finite (MirrorFiber d) := by
  let D := diagonal d
  let S := diagonalSet
  have h : Gauge.Plane.Pole.Sample S D := diagonal_sample a
  let Z := MirrorFiber d
  let u (i : Idx 4 × Idx 4) (z : Z) := z.val i.1 i.2
  let R (i) := Set.range (u i)
  have b (i : Entry 4) : Set.Finite (R i) := by
    by_contra n
    let := Set.infinite_coe_iff.mpr n
    let y := Infinite.natEmbedding (R i)
    choose W g using fun n => (y n).property
    let X : ℕ → ComplexMat 4 := fun n => (W n).val
    have k : Function.Injective (stack X i.1 i.2) := by
      intro x z f
      apply y.injective
      apply Subtype.ext
      rw [← g,← g]
      exact f
    obtain ⟨ψ,p⟩ := sequence_model
    obtain ⟨f⟩ := complex_model
    obtain ⟨φ,w⟩ := conjugate (sequence_independent h.independent ψ p k)
      (Gauge.Plane.Pole.marked h.independent (constantEmbedding f) (special_parameter f))
    let A := ψ.mapMatrix (stack (fun _ => D))
    let B := ψ.mapMatrix (stack X)
    have z : φ.mapMatrix A=f.mapMatrix (datum D) := by
      ext j l : 1
      by_cases u : (j,l)∈S
      · exact w (some ⟨(j,l),u⟩)
      change φ (ψ (fun _ => D j l))=f (HahnSeries.C (D j l))
      rw [h.off j l u,show (fun _ : ℕ => (0:ℂ))=(0:Seq) from rfl,map_zero,map_zero,
        map_zero,map_zero]
    let Y := f.symm.mapMatrix (φ.mapMatrix B)
    have r : f.mapMatrix Y=φ.mapMatrix B := Matrix.ext fun _ _ => f.apply_symm_apply _
    have v : critical (datum D) Y := by
      rw [Series.transport f,← z,r,← Series.transport φ]
      exact stack_critical ψ (fun _ => D) X (fun j => (W j).property.1)
    have t : Sector Y := by
      intro i j hij
      have u : stack X i j=0 := by
        funext n
        exact sector_of_mirror (W n).property.2 i j hij
      change f.symm (φ (ψ (stack X i j)))=0
      rw [u,map_zero,map_zero,map_zero]
    have b := block_bounded a v ⟨datum_low _,part_data _⟩ t
    have y : Y i.1 i.2=parameter⁻¹ := f.symm_apply_eq.mpr (w none)
    apply unbounded_parameter
    rw [← y]
    exact b i.1 i.2
  let : ∀ i, Finite ↥(R i) := fun i => (b i).to_subtype
  let f : Z → (∀ i, ↥(R i)) := fun z i => ⟨u i z,z,rfl⟩
  exact Finite.of_injective f (fun _ _ k =>
    Subtype.ext (Matrix.ext fun i j => congrArg Subtype.val (congrFun k (i,j))))

#print axioms no_mirror_direction
#print axioms off_block_leading
#print axioms mirror_bounded
#print axioms mirror_finite

end SP03.Series.MirrorRoute
