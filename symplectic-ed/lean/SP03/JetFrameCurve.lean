module
public import SP03.JetFrameCurveSweep

/-! Exact second-order datum and constant Laurent terms for a free shell perturbation. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

open DiagPole

theorem parameter_step (A : ComplexMat 4) : parameter • mono 1 A = mono 2 A := by
  rw [← shrinking,smul_smul,← sq,shrink2]

theorem parameter_add_two (A B : ComplexMat 4) : mono 2 (A+B) = mono 2 A + mono 2 B := by
  rw [← parameter_step,mono_add,DiagPhase.scalar_plus,parameter_step,parameter_step]

theorem linear_step {X : Mat 4 F} {A V : ComplexMat 4}
    (k : DiagPhase.Jet X A V) : low 3 (parameter • X - (mono 1 A + mono 2 V)) := by
  have q := rate_low 1 (show low 2 _ from k)
  change low (2+1) (parameter • (X - (DiagPole.put A + mono 1 V))) at q
  rwa [show (2:ℚ)+1=3 by norm_num,DiagPhase.scalar_minus,DiagPhase.scalar_plus,
    shrinking,parameter_step] at q

theorem quadratic_step {X : Mat 4 F} {A : ComplexMat 4}
    (k : low 1 (X - datum A)) : low 3 (parameter^2 • X - mono 2 A) := by
  have q := rate_low 1 (rate_low 1 k)
  change low (1+1+1) (parameter • parameter • (X - DiagPole.put A)) at q
  rwa [show (1:ℚ)+1+1=3 by norm_num,smul_smul,← sq,DiagPhase.scalar_minus,shrink2] at q

theorem curve_input (L R : ComplexMat 4) {P T T₂ : JetFrame.M ℂ}
    {p : JetFrame.Plan ℂ} {w : JetFrame.Plan F} {t : JetFrame.Plan ℂ}
    (a : JetFrame.Plan.Over p w) (b : JetFrame.Plan.DiffAt p w t) (v : w.finite=arc P T T₂) :
    low 3 (input (put L) (put R) w parameter -
      (datum (data L R P) + mono 1 (data L R (T+p.linear)) +
        mono 2 (data L R (T₂ + p.dlin t + p.quadratic)))) := by
  have x := linear_step (diff_data L R b.linear)
  have y := quadratic_step (steady_data L R a.quadratic b.fixed.quadratic)
  rw [input,v,arc_data,data_add,data_add,data_add,mono_add,parameter_add_two,parameter_add_two]
  convert x.add y using 1
  abel

theorem curve_solution (L R : ComplexMat 4)
    {p : JetFrame.Plan ℂ} {w : JetFrame.Plan F}
    (a : JetFrame.Plan.Over p w) (b : JetFrame.Plan.Fixed w) :
    low 1 (solution (put L) (put R) w parameter -
      (mono (-1) (L * DiagPole.lead ℂ * Rᵀ) + datum (basis L R p.middle))) := by
  have e : put (DiagPole.lead ℂ) = DiagPole.lead F := by
    rw [DiagPole.lead,DiagPole.Plan.put_off,DiagPole.Plan.put_unit11]
    rfl
  have h := rate_inv (show (1:ℂ) ≠ 0 by norm_num) (L * DiagPole.lead ℂ * Rᵀ)
  rw [inv_one,one_smul] at h
  have x := steady_basis L R a.middle b.middle
  have y := rate_low 1 (low_basis L R (over_join.mp a.last).1)
  rw [zero_add] at y
  rw [solution_expansion,← e,← DiagPole.put_tr,← map_mul,← map_mul,← h]
  change low 1 ((rate 1)⁻¹ • _ + _ + (rate 1) • _ - _)
  convert x.add y using 1
  abel

theorem curve {D L R : ComplexMat 4} {P T T₂ : JetFrame.M ℂ}
    (f : DiagPole.Frame L R DiagPole.e) (s : Shape P)
    (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace ≠ 0)
    (d : D*R=L*join P) (h : FreeBlocks T) (h₂ : FreeBlocks T₂) :
    ∃ U X : Mat 4 F, critical U X ∧
      low 1 (X-(mono (-1) (L*DiagPole.lead ℂ*Rᵀ) + datum (basis L R (canonical P).middle))) ∧
      low 3 (U-(datum D + mono 1 (data L R (T+(canonical P).linear)) +
        mono 2 (data L R (T₂ + linearDeriv P T + (canonical P).quadratic)))) := by
  have g := arc_diff P T T₂
  obtain ⟨v,w,a⟩ := canonical_lift g.over (arc_shape s h h₂) hd ht
  have i : DiagPole.ei ≠ 0 := by
    intro u
    have b := DiagPole.ei_sq
    simp [u] at b
  have m := diff_solve g hd ht
  have b := curve_input L R a m w
  have e : data L R P = D := by
    rw [data,← d,Matrix.mul_assoc,DiagPole.back_right f.right,Matrix.mul_one]
  rw [e] at b
  exact ⟨_,_,critical_pair f.put_frame v (rate_ne (show (1:ℂ)≠0 by norm_num)) i,
    curve_solution L R a m.fixed,b⟩

#print axioms curve

end SP03.Series.JetFrame
end
