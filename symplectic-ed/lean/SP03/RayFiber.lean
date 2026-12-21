module
public import SP03.RayBalance
public import SP03.SparseFinite

/-! The ED correspondence has constant finite length over the entire punctured line in a generic direction. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Ray
open Matrix Gauge.Plane.Pole

variable {m : ℕ} {D : ComplexMat m} {s : ℂ}

theorem product_diff (d : Derivation ℚ ℂ ℂ) (s : ℂ) (D : ComplexMat m) :
    md d (s • D) = s • md d D + d s • D := by
  ext i j
  simp [md,Derivation.leibniz,mul_comm]

theorem integral_ray (a : AlgebraicIndependent ℚ (flat D)) (u : s≠0) :
    EdIntegral (s • D) := by
  intro U X c h
  by_cases z : X=0
  · rw [z]; exact fun _ _ _ _ => rfl
  obtain ⟨q,l,w⟩ := leading z
  refine l.mono (le_of_not_gt fun t => ?_)
  have f := first_zero c h.1 l t t
  rw [h.2,pairing,Matrix.mul_smul,trace_smul,smul_eq_mul] at f
  have e := (mul_eq_zero.mp f).resolve_left u
  obtain ⟨g⟩ := complex_model
  apply w
  ext i j
  obtain ⟨d,p⟩ := independent_free a (flat (Matrix.single i j 1))
  have r : md d D=Matrix.single i j 1 := Matrix.ext fun k l => p (k,l)
  have y := critical_perpendicular ((transport g _ _).mp c) l t.ne h.1 d
  rw [h.2,product_diff,r,pairing,Matrix.mul_add,trace_add,Matrix.mul_smul,Matrix.mul_smul,
    trace_smul,trace_smul,e,smul_zero,add_zero,trace_mul_comm,trace_single_mul,one_smul,
    transpose_apply,smul_eq_mul] at y
  exact (mul_eq_zero.mp y).resolve_left u


open Filter
theorem mark_scalar {σ : Type} [Finite σ] {d : σ → ℂ} (a : AlgebraicIndependent ℚ d)
    (u : s≠0) (ψ : Seq →+* ℂ) (p : ∀ y, (∀ᶠ n in atTop, y n≠0) → ψ y≠0)
    {x : Seq} (b : Function.Injective x) (f : F ≃+* ℂ) :
    ∃ (φ : ℂ ≃+* ℂ) (t : ℂ), t≠0 ∧ φ (ψ x)=f parameter⁻¹ ∧
      (∀ i, φ (ψ (fun _ => d i))=constantEmbedding f (d i)) ∧
      φ (ψ (fun _ => s))=constantEmbedding f t := by
  by_cases k : AlgebraicIndependent ℚ (fun i : Option σ => i.elim s d)
  · obtain ⟨φ,w⟩ := conjugate (sequence_independent k ψ p b)
      (Gauge.Plane.Pole.marked k (constantEmbedding f) (special_parameter f))
    exact ⟨φ,s,u,w none,fun i => w (some (some i)),w (some none)⟩
  obtain ⟨φ,w⟩ := conjugate (sequence_independent a ψ p b)
    (Gauge.Plane.Pole.marked a (constantEmbedding f) (special_parameter f))
  let g := φ.toRingHom.comp (ψ.comp (Pi.constRingHom ℕ ℂ))
  have r : g s ∈ Set.range (constantEmbedding f) := by
    by_contra n
    have h := Gauge.Plane.Pole.marked a (constantEmbedding f) n
    have e : (fun i : Option σ => i.elim (g s) (constantEmbedding f ∘ d)) =
        g ∘ (fun i : Option σ => i.elim s d) := by
      funext i
      cases i with
      | none => rfl
      | some j => exact (w (some j)).symm
    rw [e] at h
    let j : ℂ →ₐ[ℚ] ℂ := { g with commutes' := by intro r; simp }
    exact k (AlgebraicIndependent.of_comp (f:=j) h)
  obtain ⟨t,e⟩ := r
  refine ⟨φ,t,?_,w none,fun i => w (some i),e.symm⟩
  rintro rfl
  rw [map_zero] at e
  exact (map_ne_zero_iff g g.injective).mpr u e.symm


theorem finite_ray (a : AlgebraicIndependent ℚ (flat D)) (unit : s≠0) :
    Finite {X // critical (s • D) X} := by
  let Z := {X // critical (s • D) X}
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
    obtain ⟨φ,t,t0,mark,w,c⟩ := mark_scalar a unit ψ p k f
    let A := ψ.mapMatrix (stack (fun _ => s • D))
    let B := ψ.mapMatrix (stack X)
    have z : φ.mapMatrix A=f.mapMatrix (datum (t • D)) := by
      ext j l : 1
      change φ ((ψ.comp (Pi.constRingHom ℕ ℂ)) (s * D j l))=constantEmbedding f (t * D j l)
      rw [map_mul,map_mul,map_mul]
      exact congrArg₂ (· * ·) c (w (j,l))
    let Y := f.symm.mapMatrix (φ.mapMatrix B)
    have r : f.mapMatrix Y=φ.mapMatrix B := Matrix.ext fun _ _ => f.apply_symm_apply _
    have v : critical (datum (t • D)) Y := by
      rw [Series.transport f,← z,r,← Series.transport φ]
      exact stack_critical ψ (fun _ => s • D) X (fun j => (W j).property)
    have b := integral_ray a t0 v ⟨datum_low _,part_data _⟩
    have y : Y i.1 i.2=parameter⁻¹ := f.symm_apply_eq.mpr mark
    apply unbounded_parameter
    rw [← y]
    exact b i.1 i.2
  let : ∀ i, Finite ↥(R i) := fun i => (b i).to_subtype
  let f : Z → (∀ i, ↥(R i)) := fun z i => ⟨u i z,z,rfl⟩
  exact Finite.of_injective f (fun _ _ k =>
    Subtype.ext (Matrix.ext fun i j => congrArg Subtype.val (congrFun k (i,j))))



theorem length_ray (a : AlgebraicIndependent ℚ (flat D)) (u : s≠0) :
    Module.Finite ℂ (PrimeFiber.AlgebraAt (s • D)) ∧
    Module.finrank ℂ (PrimeFiber.AlgebraAt (s • D)) = edDegree m :=
  ⟨finite_length (finite_ray a u),finite_specialization (finite_ray a u) (integral_ray a u)⟩

end SP03.Series.Ray
end
