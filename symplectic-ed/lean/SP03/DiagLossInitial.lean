module
public import SP03.DiagLossFree

/-! Counting poles on any deformation whose first perturbation is independent of the diagonal. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagonalLoss
open Matrix Gauge.Plane.Pole PrimeLift PrimeFiber
variable {m n : ℕ} {D V : ComplexMat m} {U Z : Mat m F}

open Triple.Census Triple.FourSplit Module

variable {d : Idx m → ℂ} {Y : Mat m F} {p : ℚ}

theorem input_reduction (d : Idx m → ℂ) (j : low p Y) (v : 0<p) :
    over (diagonal d) (BoundaryRoute.input d Y) := by
  refine ⟨(datum_low _).add (j.mono v.le),?_⟩
  rw [BoundaryRoute.input,part_add,part_data,low_iff.mp j _ v,add_zero]

theorem count_input (f : Finite (Fiber d)) (j : low p Y) (v : 0<p)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y)))) :
    finrank ℂ (AlgebraAt (diagonal d)) + Nat.card (Esc (BoundaryRoute.input d Y)) =
      edDegree m := by
  obtain ⟨g⟩ := complex_model
  exact length_add_poles f (input_reduction d j v) (independent_input g j h)

theorem any_pole_iff (f : Finite (Fiber d)) (j : low p Y) (v : 0<p)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y)))) :
    ¬EdIntegral (diagonal d) ↔ Nonempty (Esc (BoundaryRoute.input d Y)) := by
  refine ⟨fun b => ?_,?_⟩
  · have e := count_input f j v h
    have k : finrank ℂ (AlgebraAt (diagonal d)) < edDegree m := strict_of_pole f b
    exact Nat.card_pos_iff.mp (by omega :
      0 < Nat.card (Esc (BoundaryRoute.input d Y))) |>.1
  rintro ⟨⟨⟨X,c⟩,b⟩⟩ e
  exact b (e c (input_reduction d j v))

theorem ray_criterion (f : Finite (Fiber d)) {V : ComplexMat m}
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat V))) :
    ¬EdIntegral (diagonal d) ↔ Nonempty (Esc (BoundaryRoute.input d (mono 1 V))) :=
  any_pole_iff f (mono_low 1 V) one_pos (by rw [part_mono]; exact h)

theorem count_four (d : Idx 4 → ℂ) (f : Finite (Fiber d)) {Y : Mat 4 F}
    (j : low p Y) (v : 0<p) (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y)))) :
    loss d = Nat.card (Esc (BoundaryRoute.input d Y)) := by
  obtain ⟨g⟩ := complex_model
  exact loss_eq_poles f (input_reduction d j v) (independent_input g j h)

theorem exact_ray {d : Idx 4 → ℂ} (f : Finite (Fiber d)) {V : ComplexMat 4}
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat V))) :
    GenericCount 4 31392 ↔
      32 * finrank ℂ (mirrorMinus d) + Nat.card (Esc (BoundaryRoute.input d (mono 1 V))) =
        24416 := by
  have k : finrank ℂ (A d) + Nat.card (Esc (BoundaryRoute.input d (mono 1 V))) =
      edDegree 4 := count_input f (mono_low 1 V) one_pos (by rw [part_mono]; exact h)
  have a : AlgebraicIndependent ℚ d := h.comp Sum.inl Sum.inl_injective
  rw [length_thirty_two a f] at k
  rw [generic_iff_degree]
  omega

end SP03.Series.DiagonalLoss
end
