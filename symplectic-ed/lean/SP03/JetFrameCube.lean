module
public import SP03.JetFrameCubeTerms

/-! A cubic perturbation of the free blocks and exact criticality of its Laurent realization. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

open DiagPole

theorem cube_solution (L R : ComplexMat 4)
    {p t : JetFrame.Plan ℂ} {w : JetFrame.Plan F}
    (a : JetFrame.Plan.Over p w) (b : JetFrame.Plan.DiffAt p w t) :
    low 2 (solution (put L) (put R) w parameter -
      (mono (-1) (L * DiagPole.lead ℂ * Rᵀ) + datum (basis L R p.middle) +
       mono 1 (basis L R (p.dmiddle t + p.last)))) := by
  have e : put (DiagPole.lead ℂ) = DiagPole.lead F := by
    rw [DiagPole.lead,DiagPole.Plan.put_off,DiagPole.Plan.put_unit11]
    rfl
  have h := rate_inv (show (1:ℂ) ≠ 0 by norm_num) (L * DiagPole.lead ℂ * Rᵀ)
  rw [inv_one,one_smul] at h
  change parameter⁻¹ • put (L * DiagPole.lead ℂ * Rᵀ) = _ at h
  have x := diff_basis L R b.middle
  unfold DiagPhase.Jet at x
  have y := regular_step (steady_basis L R a.last b.fixed.last)
  rw [solution_expansion,← e,← DiagPole.put_tr,← map_mul,← map_mul,h,basis_add,mono_add]
  convert x.add y using 1
  abel

theorem cube_input (L R : ComplexMat 4) {P T T₂ T₃ : JetFrame.M ℂ}
    (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace ≠ 0)
    (v : (canonical (cubic P T T₂ T₃)).finite = cubic P T T₂ T₃) :
    low 4 (input (put L) (put R) (canonical (cubic P T T₂ T₃)) parameter -
      (datum (data L R P) + mono 1 (data L R (T+(canonical P).linear)) +
       mono 2 (data L R (T₂ + linearDeriv P T + (canonical P).quadratic)) +
       mono 3 (data L R (T₃ + linearDeriv P T₂ + linThird P T + quadDeriv P T)))) := by
  have a := diff_solve (cubic_diff P T T₂ T₃) hd ht
  have x := cubic_step₁ (cubic_linear (T:=T) (T₂:=T₂) (T₃:=T₃) L R hd ht)
  have y := cubic_step₂ (diff_data L R a.quadratic)
  rw [input,v,cubic_data]
  simp only [data_add,mono_add,parameter_add_two,parameter_add_three] at x y ⊢
  unfold quadDeriv
  convert x.add y using 1
  abel

theorem cube {D L R : ComplexMat 4} {P T T₂ T₃ : JetFrame.M ℂ}
    (f : DiagPole.Frame L R DiagPole.e) (s : Shape P)
    (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace ≠ 0)
    (d : D*R=L*join P) (h : FreeBlocks T) (h₂ : FreeBlocks T₂) (h₃ : FreeBlocks T₃) :
    ∃ U X : Mat 4 F, critical U X ∧
      low 2 (X-(mono (-1) (L*DiagPole.lead ℂ*Rᵀ) + datum (basis L R (canonical P).middle) +
        mono 1 (basis L R (middleDeriv P T + (canonical P).last)))) ∧
      low 4 (U-(datum D + mono 1 (data L R (T+(canonical P).linear)) +
        mono 2 (data L R (T₂ + linearDeriv P T + (canonical P).quadratic)) +
        mono 3 (data L R (T₃ + linearDeriv P T₂ + linThird P T + quadDeriv P T)))) := by
  have g := cubic_diff P T T₂ T₃
  obtain ⟨v,w,a⟩ := canonical_lift g.over (cubic_shape s h h₂ h₃) hd ht
  have i : DiagPole.ei ≠ 0 := by
    intro u
    have b := DiagPole.ei_sq
    simp [u] at b
  have m := diff_solve g hd ht
  have b := cube_input L R hd ht w
  have e : data L R P = D := by
    rw [data,← d,Matrix.mul_assoc,DiagPole.back_right f.right,Matrix.mul_one]
  rw [e] at b
  exact ⟨_,_,critical_pair f.put_frame v (rate_ne (show (1:ℂ)≠0 by norm_num)) i,
    cube_solution L R a m,b⟩

#print axioms cube

end SP03.Series.JetFrame
end
