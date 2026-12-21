module
public import SP03.JetFramePut

/-! Exact Hahn realization over a prescribed diagonal via the general
two-by-two block solve. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix DiagPole Gauge.Plane.Pole
set_option maxHeartbeats 2800000
variable {d : Idx 4 → ℂ} {L R : ComplexMat 4} {p : JetFrame.Plan ℂ}

theorem scaled_solution {K : Type} [Field K] (L R : Mat 4 K) (p : JetFrame.Plan K)
    {t : K} (n : t ≠ 0) :
    t • solution L R p t = L * DiagPole.lead K * Rᵀ +
      t • basis L R p.middle + t^2 • basis L R p.last := by
  rw [solution_expansion,smul_add,smul_add,smul_smul,mul_inv_cancel₀ n,
    one_smul,smul_smul,sq]

theorem exact_part (L R : ComplexMat 4) (p : JetFrame.Plan ℂ) :
    let X := solution (put L) (put R) p.lift parameter
    low (-1) X ∧ part (-1) X = L * DiagPole.lead ℂ * Rᵀ := by
  intro X
  have v : over (L * DiagPole.lead ℂ * Rᵀ) (scale X) := by
    have h := over_quad (L * DiagPole.lead ℂ * Rᵀ) (basis L R p.middle) (basis L R p.last)
    have e : put (DiagPole.lead ℂ) = DiagPole.lead F := by
      rw [DiagPole.lead,DiagPole.Plan.put_off,DiagPole.Plan.put_unit11]
      rfl
    rw [map_mul,map_mul,e,DiagPole.put_tr,put_basis,put_basis,p.put_middle,p.put_last] at h
    unfold X scale
    rwa [scaled_solution _ _ _ nonzero]
  have l : low (-1) X := low_iff.mpr fun r h => by
    rw [← part_shift]
    exact low_iff.mp v.1 _ (by linarith)
  refine ⟨l,?_⟩
  have b := part_shift X (-1)
  rw [neg_add_cancel,v.2] at b
  exact b.symm

theorem realizes (f : DiagPole.Frame L R DiagPole.e) (v : p.Valid)
    (c : diagonal d * R = L * join p.finite) :
    DiagPole.Realizes d (L * DiagPole.lead ℂ * Rᵀ) := by
  have h := constant_eq f c
  have i : DiagPole.ei ≠ 0 := by
    intro z
    have u := DiagPole.ei_sq
    simp [z] at u
  have u := critical_pair f.put_frame (p.lift_valid v) nonzero i
  refine ⟨data L R p.linear,data L R p.quadratic,_,?_,exact_part L R p⟩
  rw [← shrinking,← shrink2]
  change critical (put (diagonal d) + parameter • put (data L R p.linear) +
    parameter^2 • put (data L R p.quadratic)) _
  rw [← h,put_data,put_data,put_data,p.put_finite,p.put_linear,p.put_quadratic]
  exact u

end SP03.Series.JetFrame
end
