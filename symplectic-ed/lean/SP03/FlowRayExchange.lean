module
public import SP03.FlowRayTransfer
public import SP03.FlowRayPencil

/-! Transitivity on a simple quadratic cut interchanges the two branch tests. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss BoundaryRoute Gauge.Plane.Pole
set_option maxHeartbeats 2500000
variable {d : I → ℂ} {V : M}

def Quadratic (d : I → ℂ) (V : M) (u : ℂ) :=
  u^2 * topCoeff d V false Complex.I 1 + 2*u*middle d V false Complex.I 1 +
    bottom d V false Complex.I 1 = 0

def Swappable (d : I → ℂ) (V : M) :=
  ∃ (u v : ℂ) (f : ℂ ≃ₐ[constants d] ℂ), u ≠ v ∧ Quadratic d V u ∧ Quadratic d V v ∧
    f.toRingEquiv.mapMatrix V=V ∧ f u=v

theorem Swappable.both (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (s : Swappable d V) (b : MovingExample d) :
    ∀ u, SimpleCut d V u → MovingTerm d V u := by
  obtain ⟨u,v,f,n,p,q,m,e⟩ := s
  have exhaust (w : ℂ) (r : SimpleCut d V w) : w=u ∨ w=v :=
    roots_exhaust (top_nonzero a h) n p q r.2.2
  obtain ⟨t,c,y⟩ := moving_one_at h b
  have both : MovingTerm d V u ∧ MovingTerm d V v := by
    rcases exhaust t c with rfl|rfl
    · exact ⟨y,e ▸ move_term y f m⟩
    have l := (map_simpleCut (fixes_chart f) V t).mp c
    rw [m] at l
    have r := (exhaust (f t) l).resolve_right (fun z => n (f.injective (e.trans z.symm)))
    exact ⟨r ▸ move_term y f m,y⟩
  intro w j
  rcases exhaust w j with rfl|rfl
  · exact both.1
  exact both.2

theorem poles_from_examples (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (i : ∀ k, FixedExample d k) (b : MovingExample d)
    (s : ∃ W, FreeRay d W ∧ Swappable d W) :
    416 ≤ Nat.card (Esc (ray d V)) := by
  obtain ⟨W,w,t⟩ := s
  obtain ⟨g⟩ := complex_model
  have l := independent_input g (mono_low 1 V) (by rw [part_mono]; exact h.joint a)
  exact seven_count a l twist_ray (all_fixed h i) (h.clear a) (all_moving h w (t.both a w b))

end SP03.Series.DiagPhase.FlowPole
end
