module
public import SP03.DiagLossPerturb

/-! Loss is positive exactly when the Hahn integrality condition fails, with explicit rank-four consequences. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagonalLoss
open Matrix Gauge.Plane.Pole PrimeLift PrimeFiber
variable {m n : ℕ} {D V : ComplexMat m} {U Z : Mat m F}

open Module

theorem strict_of_pole (f : Finite {Y // critical D Y}) (b : ¬EdIntegral D) :
    finrank ℂ (AlgebraAt D) < edDegree m := by
  unfold EdIntegral at b
  push Not at b
  obtain ⟨_,_,c,h,v⟩ := b
  obtain ⟨g⟩ := complex_model
  obtain ⟨_,_,u,a,w,k⟩ := generic_pole g c h v
  exact strict_of_independent f w a u k

theorem equality_iff_integral (f : Finite {Y // critical D Y}) :
    finrank ℂ (AlgebraAt D) = edDegree m ↔ EdIntegral D := by
  refine ⟨fun h => ?_,finite_specialization f⟩
  by_contra b
  exact (strict_of_pole f b).ne h

open Triple.FourSplit Triple.Census
variable {d : Idx 4 → ℂ}

theorem loss_eq_poles (f : Finite (Fiber d)) {W : Mat 4 F}
    {g : F ≃+* ℂ} (h : over (diagonal d) W)
    (a : AlgebraicIndependent ℚ (flat (g.mapMatrix W))) :
    loss d = Nat.card (Esc W) := by
  unfold loss A
  rw [← length_add_poles f h a,Nat.add_sub_cancel_left]

theorem loss_iff (f : Finite (Fiber d)) :
    loss d = 0 ↔ EdIntegral (diagonal d) := by
  have t : finrank ℂ (A d) ≤ edDegree 4 := length_le_degree f
  rw [← equality_iff_integral f]
  change loss d = 0 ↔ finrank ℂ (A d) = edDegree 4
  unfold loss
  omega

theorem pole_consequences (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    (b : ¬EdIntegral (diagonal d)) :
    2 ≤ loss d ∧ 6978 + 32 * finrank ℂ (mirrorMinus d) ≤ edDegree 4 ∧
    (GenericCount 4 31392 → finrank ℂ (mirrorMinus d) ≤ 762 ∧
      32 ≤ loss d ∧ 32 ∣ loss d) := by
  have h : finrank ℂ (A d) < edDegree 4 := strict_of_pole f b
  obtain ⟨k,t⟩ := degree_even (m:=4) (by decide)
  have e := length_thirty_two v f
  rw [generic_iff_degree]
  unfold loss
  omega

end SP03.Series.DiagonalLoss
end
