module
public import SP03.SymmetricCutFamily

/-! The symmetric deformation preserves generic length, including multiplicity. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
open PrimeFiber PrimeLift
set_option maxHeartbeats 2000000

variable {x : Params}

theorem diff_data (a : AlgebraicIndependent ℚ x) (v : Params) :
    ∃ δ : Derivation ℚ ℂ ℂ, md δ (data x) = data v := by
  obtain ⟨δ,w⟩ := independent_free a v
  refine ⟨δ,Matrix.ext fun i j => ?_⟩
  change δ ((slot i j).elim 0 x)=(slot i j).elim 0 v
  cases slot i j with
  | none => exact map_zero δ
  | some l => exact w l

theorem two_entries (b : Bool) :
    data (Pi.single (.inr b) (1:ℂ) : Params) =
      Matrix.single vertex (if b then second else first) 1 +
      Matrix.single (if b then second else first) vertex 1 := by
  have t : ∀ (b : Bool) i j, slot i j=some (.inr b) ↔
      (vertex=i ∧ (if b then second else first)=j) ∨
      ((if b then second else first)=i ∧ vertex=j) := by decide +kernel
  ext i j
  rw [Matrix.add_apply,Matrix.single_apply,Matrix.single_apply]
  have u (i j : I) :
      data (Pi.single (.inr b) (1:ℂ) : Params) i j =
        if slot i j=some (.inr b) then 1 else 0 := by
    simp only [data,of_apply]
    cases slot i j <;> simp [Pi.single_apply]
  simp only [u,t]
  have v : vertex ≠ (if b then second else first) := by cases b <;> decide
  split_ifs <;> grind

theorem no_escape (a : AlgebraicIndependent ℚ x) : EdIntegral (data x) := by
  intro U Z h b
  by_contra e
  obtain ⟨f⟩ := complex_model
  have c' := (Series.transport f _ _).mp h
  have v : Z≠0 := by rintro rfl; exact e (fun _ _ _ _ => rfl)
  obtain ⟨q,l,n⟩ := leading v
  have k : q<0 := lt_of_not_ge fun u => e (l.mono u)
  have c := transpose_branch h
  have t := orth_critical h b.1 l
  have r := orth_critical c b.1.tr l.tr
  rw [b.2] at t
  rw [part_transpose,part_transpose,b.2] at r
  have perp (w : Params) : pairing (part q Z) (data w)=0 := by
    obtain ⟨δ,j⟩ := diff_data a w
    have z := critical_perpendicular c' l k.ne b.1 δ
    rwa [b.2,j] at z
  apply n
  refine independent_clear a _ ?_ t r ?_ ?_
  · refine ⟨infinity_critical h b.1 l k,?_⟩
    rw [transpose_zero,← part_transpose]
    exact infinity_critical c b.1.tr l.tr k
  · intro i
    have p := perp (base (Pi.single i 1))
    rw [at_base,diagonal_single,pairing,trace_mul_comm,trace_single_mul,one_smul,transpose_apply] at p
    exact p
  have w (j : Bool) :
      part q Z vertex (if j then second else first) +
      part q Z (if j then second else first) vertex=0 := by
    have p := perp (Pi.single (.inr j) 1)
    rwa [two_entries,pairing,trace_mul_comm,Matrix.add_mul,trace_add,
      trace_single_mul,trace_single_mul,one_smul,one_smul,transpose_apply,transpose_apply] at p
  exact ⟨w false,w true⟩

/-- A transcendental extra entry would give a pole over the constant datum. -/
theorem finite_fiber (a : AlgebraicIndependent ℚ x) : Finite {X // critical (data x) X} := by
  let Z := {X // critical (data x) X}
  let u (i : Entry 4) (z : Z) := z.val i.1 i.2
  let R (i) := Set.range (u i)
  have b (i : Entry 4) : Set.Finite (R i) := by
    by_contra n
    let := Set.infinite_coe_iff.mpr n
    let y := Infinite.natEmbedding (R i)
    choose W g using fun n => (y n).property
    let X : ℕ → M := fun n => (W n).val
    have k : Function.Injective (stack X i.1 i.2) := by
      intro t z e
      apply y.injective
      apply Subtype.ext
      rw [← g,← g]
      exact e
    obtain ⟨ψ,p⟩ := sequence_model
    obtain ⟨f⟩ := complex_model
    obtain ⟨φ,w⟩ := conjugate (sequence_independent a ψ p k)
      (Pole.marked a (constantEmbedding f) (special_parameter f))
    let A := ψ.mapMatrix (stack (fun _ => data x))
    let B := ψ.mapMatrix (stack X)
    have z : φ.mapMatrix A=f.mapMatrix (datum (data x)) := by
      ext j l : 1
      change φ (ψ (Pi.constRingHom ℕ ℂ ((slot j l).elim 0 x))) =
        f (HahnSeries.C ((slot j l).elim 0 x))
      cases slot j l with
      | none => simp
      | some s => exact w (some s)
    let Y := f.symm.mapMatrix (φ.mapMatrix B)
    have r : f.mapMatrix Y=φ.mapMatrix B := Matrix.ext fun _ _ => f.apply_symm_apply _
    have v : critical (datum (data x)) Y := by
      rw [Series.transport f,← z,r,← Series.transport φ]
      exact stack_critical ψ (fun _ => data x) X (fun j => (W j).property)
    have j := no_escape a v ⟨datum_low _,part_data _⟩
    have l : Y i.1 i.2=parameter⁻¹ := f.symm_apply_eq.mpr (w none)
    apply unbounded_parameter
    rw [← l]
    exact j i.1 i.2
  let : ∀ i, Finite ↥(R i) := fun i => (b i).to_subtype
  let f : Z → (∀ i, ↥(R i)) := fun z i => ⟨u i z,z,rfl⟩
  exact Finite.of_injective f (fun _ _ k =>
    Subtype.ext (Matrix.ext fun i j => congrArg Subtype.val (congrFun k (i,j))))

theorem length (a : AlgebraicIndependent ℚ x) :
    Module.Finite ℂ (AlgebraAt (data x)) ∧ Module.finrank ℂ (AlgebraAt (data x)) = edDegree 4 :=
  ⟨finite_length (finite_fiber a),finite_specialization (finite_fiber a) (no_escape a)⟩

#print axioms length

end SP03.SymmetricCut
end
