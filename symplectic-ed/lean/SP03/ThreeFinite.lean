module
public import SP03.ThreeInfinity
public import SP03.PlaneFibre
public import SP03.PrimeSystem

/-! Finiteness on a diagonal in dimension six for the original and limiting systems. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole


variable {Y G : ComplexMat 3} {d : Idx 3 → ℂ} {i j k : Fin 3}
open Pencil

open PrimeLift

theorem three_marked {i j : Idx 3}
    (a : AlgebraicIndependent ℚ (fun l : Option (Idx 3) => l.elim (Y i j) d))
    (h : central (diagonal d) Y ∨ critical (diagonal d) Y) : False := by
  have b : AlgebraicIndependent ℚ d := a.comp some (Option.some_injective _)
  obtain ⟨f⟩ := complex_model
  obtain ⟨g,u⟩ := conjugate a (marked b (constantEmbedding f) (special_parameter f))
  let X := f.symm.mapMatrix (g.mapMatrix Y)
  have x : f.mapMatrix X=g.mapMatrix Y := Matrix.ext fun _ _ => f.apply_symm_apply _
  have t : f.mapMatrix (datum (diagonal d))=g.mapMatrix (diagonal d) := by
    ext k l
    by_cases e : k=l
    · subst l
      change f (HahnSeries.C (diagonal d k k))=g (diagonal d k k)
      rw [diagonal_apply_eq]
      exact (u (some k)).symm
    change f (HahnSeries.C (diagonal d k l))=g (diagonal d k l)
    rw [diagonal_apply_ne _ e,map_zero,map_zero,map_zero]
  have p : low 0 X := by
    rcases h with h|h
    · apply no_escape_three b (f:=f) (U:=datum (diagonal d)) _ ⟨datum_low _,part_data _⟩
      rw [t,x]
      exact change_centre (diagonal d) Y (RingHom.id ℂ) g.toRingHom h
    apply ed_no_escape_three b (U:=datum (diagonal d)) _ ⟨datum_low _,part_data _⟩
    rw [Series.transport f,t,x]
    exact (Series.transport g _ _).mp h
  have v : X i j=parameter⁻¹ := f.symm_apply_eq.mpr (u none)
  apply unbounded_parameter
  rw [← v]
  exact p i j

theorem three_algebraic (a : AlgebraicIndependent ℚ d)
    (h : central (diagonal d) Y ∨ critical (diagonal d) Y) (i j : Idx 3) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range d)) (Y i j) := by
  by_contra b
  exact three_marked ((a.option_iff_transcendental (Y i j)).mpr b) h

theorem complex_equations {m : ℕ} (X Z : ComplexMat m) :
    critical X Z ↔ eqs X Z=0 := by
  exact ⟨fun c => congrArg matrixOf ((full_zero (flat X) (flat Z)).mpr c),
    fun e => (full_zero (flat X) (flat Z)).mp (congrArg flat e)⟩

theorem stack_critical {m : ℕ} (ψ : Seq →+* ℂ) (P Q : ℕ → ComplexMat m)
    (h : ∀ n, critical (P n) (Q n)) :
    critical (ψ.mapMatrix (stack P)) (ψ.mapMatrix (stack Q)) := by
  rw [complex_equations,← eqs_map]
  have z : eqs (stack P) (stack Q)=0 := by
    apply stack_eq
    intro n
    rw [eqs_map,stack_eval,stack_eval,map_zero]
    exact (complex_equations _ _).mp (h n)
  rw [z,map_zero]

theorem three_finite (a : AlgebraicIndependent ℚ d) (P : ComplexMat 3 → Prop)
    (h : (∀ X, P X → central (diagonal d) X) ∨ (∀ X, P X → critical (diagonal d) X)) :
    Finite {X // P X} := by
  let Z := {X // P X}
  let u (i : Idx 3 × Idx 3) (z : Z) := z.val i.1 i.2
  let R (i) := Set.range (u i)
  have b (i : Entry 3) : Set.Finite (R i) := by
    by_contra n
    let := Set.infinite_coe_iff.mpr n
    let y := Infinite.natEmbedding (R i)
    choose W g using fun n => (y n).property
    let X : ℕ → ComplexMat 3 := fun n => (W n).val
    have k : Function.Injective (stack X i.1 i.2) := by
      intro x z f
      apply y.injective
      apply Subtype.ext
      rw [← g,← g]
      exact f
    obtain ⟨ψ,p⟩ := sequence_model
    apply three_marked (Y:=ψ.mapMatrix (stack X)) (i:=i.1) (j:=i.2) (sequence_independent a ψ p k)
    rw [← constant_diagonal]
    rcases h with h|h
    · exact Or.inl (stack_central ψ _ X (fun n => h _ (W n).property))
    exact Or.inr (stack_critical ψ _ X (fun n => h _ (W n).property))
  let : ∀ i, Finite ↥(R i) := fun i => (b i).to_subtype
  let f : Z → (∀ i, ↥(R i)) := fun z i => ⟨u i z,z,rfl⟩
  exact Finite.of_injective f (fun _ _ k =>
    Subtype.ext (Matrix.ext fun i j => congrArg Subtype.val (congrFun k (i,j))))

theorem finite_central_three (a : AlgebraicIndependent ℚ d) :
    Finite {X // central (diagonal d) X} :=
  three_finite a _ (Or.inl fun _ h => h)

theorem finite_ed_three (a : AlgebraicIndependent ℚ d) :
    Finite {X // critical (diagonal d) X} :=
  three_finite a _ (Or.inr fun _ h => h)

end Pole

end SP03.Series.Gauge.Plane
end

