module
public import SP03.JetTracePrepare
public import SP03.JetTraceSteady
public import SP03.JetTraceOrdinary

/-! Exact critical matrices with the normalized first four coefficients at trace zero. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

open Jet

theorem from_regsolve {L R : ComplexMat 4} {P : M F} {P₀ : M ℂ}
    {H S z a : B F} {H₂ S₀ z₀ a₀ : B ℂ} {ρ : F} {r : ℂ}
    (f : DiagPole.Frame L R DiagPole.e) (p : Shape P) (b : RegSolve P S z a parameter)
    (l : OverM P₀ P) (u : Over₂ S₀ S) (v : Over₂ z₀ z) (w : Over₂ a₀ a)
    (t : OverCoeff r ρ) (n : r ≠ 0)
    (h : TriB H 1 0 H₂) (d : H=1+(ρ*parameter^2) • tCorner P S z a parameter) :
    Before L R (data (DiagPole.put L) (DiagPole.put R)
      (P + (ρ*parameter^2) • normTilt P S z a parameter +
       (ρ^2*parameter^4) • tRem P S z a parameter H H⁻¹)) r H₂ := by
  have ne : H.det ≠ 0 := h.diff.over.det.ne (by simp)
  have e : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ne)
  have i : DiagPole.ei ≠ 0 := by
    intro x
    have j := DiagPole.ei_sq
    simp [x] at j
  obtain ⟨_,_,g⟩ := h.inv (by simp)
  rw [inv_one] at g
  have c := (top_solve b H⁻¹).critical (HahnSeries.single_ne_zero one_ne_zero) ρ (t.ne n)
    (top_shape p H⁻¹) f.put_frame i
  have x := tRest (tOverTop l g.diff.over) u v w t
  refine ⟨_,_,H,ρ,t,n,h.diff,h.two,ne,x.1,x.2,?_,c⟩
  rw [← normalize_input p S z a parameter ρ e d]
  rfl

theorem before_jet {P V W Y : M ℂ} {q : B ℂ} {L R D : ComplexMat 4} {r μ : ℂ}
    (f : DiagPole.Frame L R DiagPole.e) (d : D*R=L*join P)
    (s : Shape P) (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace=0)
    (ht' : (spinDir P q 1 1).trace≠0) (h : tLeft P P=0)
    (h' : tLeft P (spinDir P q) + tLeft (spinDir P q) P=0)
    (g : FreeBlocks (spinDir P q)) (b : FreeBlocks V) (w : FreeBlocks W)
    (y : FreeBlocks Y) (n : r ≠ 0) :
    let T := spinDir P q
    let H₂ := r • tCorner P (tS P) (tZ P T) (tA P T V) 0
    let N := tRem P (tS P) (tZ P T) (tA P T V) 0 1 1
    ∃ U : Mat 4 F, Before L R U r H₂ ∧ low 5 (U-(datum D + mono 1 (data L R T) +
      mono 2 (data L R (V+r • traceL P q)) + mono 3 (data L R (W+r • traceK P q V+μ • traceL P q)) +
      mono 4 (data L R (Y+(r • traceX P q V W + μ • traceK P q V)+r^2 • N)))) := by
  intro T H₂ N
  obtain ⟨S,z,a,c,_,_,_,s₁,z₁,a₁,s₂,z₂⟩ := trace_solve P T V W Y hd ht ht' h h'
  have p := (steps P T V W Y).1
  have u := TriB.of_diff s₁ s₂
  have v := TriB.of_diff z₁ z₂
  have x := TriB.of_diff a₁ rfl
  have l : OverM P (tSweep P T V W Y) := fun i j => (p i j).diff.over
  have lf : FixedM (tSweep P T V W Y) := fun i j => (p i j).diff.fixed
  have m := tilt_tri p u v x
  obtain ⟨_,_,k⟩ := tCorner_tri p u v x
  have j := tRate_tri r μ
  have i := tNorm_tri k j
  obtain ⟨_,_,inv⟩ := i.inv (by simp)
  rw [inv_one] at inv
  obtain ⟨e,ef⟩ := steady_rem l lf s₁.over s₁.fixed z₁.over z₁.fixed a₁.over a₁.fixed
    i.diff.over i.diff.fixed inv.diff.over inv.diff.fixed
  have o := from_regsolve f (tSweep_shape s g b w y) c l s₁.over z₁.over a₁.over j.over n i rfl
  have l' := ordinary_before P T V W Y r μ m e ef
  exact ⟨_,o,input_before d f l'⟩

#print axioms before_jet

end SP03.Series.JetFrame
end
