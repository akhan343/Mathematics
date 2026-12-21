module
public import SP03.SparseTransport

/-! A finite special fiber from integrality over a sampled datum. A transcendental entry would give a pole. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

variable {D Y : ComplexMat m} {S : Set (Entry m)} {d : Idx m → ℂ}


theorem sample_finite (a : Sample S D) (h : EdIntegral D) :
    Finite {X // critical D X} := by
  let Z := {X // critical D X}
  let u (i : Idx m × Idx m) (z : Z) := z.val i.1 i.2
  let R (i) := Set.range (u i)
  have b (i : Entry m) : Set.Finite (R i) := by
    by_contra n
    let := Set.infinite_coe_iff.mpr n
    let y := Infinite.natEmbedding (R i)
    choose W g using fun n => (y n).property
    let X : ℕ → ComplexMat m := fun n => (W n).val
    have k : Function.Injective (stack X i.1 i.2) := by
      intro x z f
      apply y.injective
      apply Subtype.ext
      rw [← g,← g]
      exact f
    obtain ⟨ψ,p⟩ := sequence_model
    obtain ⟨f⟩ := complex_model
    obtain ⟨φ,w⟩ := conjugate (sequence_independent a.independent ψ p k)
      (marked a.independent (constantEmbedding f) (special_parameter f))
    let A := ψ.mapMatrix (stack (fun _ => D))
    let B := ψ.mapMatrix (stack X)
    have z : φ.mapMatrix A=f.mapMatrix (datum D) := by
      ext j l : 1
      by_cases u : (j,l)∈S
      · exact w (some ⟨(j,l),u⟩)
      change φ (ψ (fun _ => D j l))=f (HahnSeries.C (D j l))
      rw [a.off j l u,show (fun _ : ℕ => (0:ℂ))=(0:Seq) from rfl,map_zero,map_zero,
        map_zero,map_zero]
    let Y := f.symm.mapMatrix (φ.mapMatrix B)
    have r : f.mapMatrix Y=φ.mapMatrix B := Matrix.ext fun _ _ => f.apply_symm_apply _
    have v : critical (datum D) Y := by
      rw [Series.transport f,← z,r,← Series.transport φ]
      exact stack_critical ψ (fun _ => D) X (fun j => (W j).property)
    have b := h v ⟨datum_low _,part_data _⟩
    have y : Y i.1 i.2=parameter⁻¹ := f.symm_apply_eq.mpr (w none)
    apply unbounded_parameter
    rw [← y]
    exact b i.1 i.2
  let : ∀ i, Finite ↥(R i) := fun i => (b i).to_subtype
  let f : Z → (∀ i, ↥(R i)) := fun z i => ⟨u i z,z,rfl⟩
  exact Finite.of_injective f (fun _ _ k =>
    Subtype.ext (Matrix.ext fun i j => congrArg Subtype.val (congrFun k (i,j))))


theorem coordinate_specialization (a : Sample S D) {B : ComplexMat m} (s : ClearAt S B)
    (h : ∀ i j, (i,j)∉S → B i j=0) :
    Module.Finite ℂ (PrimeFiber.AlgebraAt D) ∧
    Module.finrank ℂ (PrimeFiber.AlgebraAt D)=edDegree m := by
  have b : EdIntegral D := sample_integral a (sample_clear a s h)
  have f := sample_finite a b
  exact ⟨finite_length f,finite_specialization f b⟩

end Pole

end SP03.Series.Gauge.Plane
end

