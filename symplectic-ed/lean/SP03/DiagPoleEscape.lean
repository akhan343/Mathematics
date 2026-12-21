module
public import SP03.DiagPoleLeading

/-! An explicit critical point with a pole over a quadratic perturbation of an independent diagonal. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPole
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 2500000

variable {d : I → ℂ}

theorem quadratic_frame {L R : M ℂ} {x y : Plan ℂ} (f : Frame L R e)
    (a : diagonal d * R = L * double (x.finitePart e) (y.finitePart e)) :
    ∃ E N : M ℂ, let X := put L * x.lift.Y y.lift parameter * (put R)ᵀ
      critical (put (diagonal d) + parameter • put E + parameter^2 • put N) X ∧ ¬ low 0 X := by
  have u : L*double (x.finitePart e) (y.finitePart e)*back R=diagonal d := by
    rw [← a,Matrix.mul_assoc,back_right f.right,Matrix.mul_one]
  have u' := congrArg put u
  rw [map_mul,map_mul,put_dbl,Plan.put_finite,Plan.put_finite,put_back] at u'
  refine ⟨L*x.linearPart y e*back R,L*double (y.quad e) (x.quad e)*back R,?_,pole f x y⟩
  have c := f.put_frame.critical_pair (x.lift.Y_sp y.lift nonzero)
    (x.lift.T_skew y.lift ei parameter)
  rw [Plan.moving x.lift y.lift ei_sq nonzero] at c
  have z {K : Type} [Field K] (A B C : M K) (t : K) :
      A * (t • B) * C = t • (A * B * C) := by rw [Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.mul_add,Matrix.add_mul,z,u'] at c
  simp only [map_mul,put_back,put_dbl,Plan.put_quad,Plan.put_linearPart]
  exact c

theorem quadratic_leading (v : AlgebraicIndependent ℚ d) :
    ∃ (E N : M ℂ) (X : M F),
      critical (put (diagonal d) + parameter • put E + parameter^2 • put N) X ∧ ¬ low 0 X ∧
      low (-1) X ∧ (part (-1) X).rank = 2 ∧ std 4 ℂ * part (-1) X = e • part (-1) X := by
  obtain ⟨L,R,x,y,f,a⟩ := frames v
  obtain ⟨E,N,c,b⟩ := quadratic_frame f a
  obtain ⟨l,k⟩ := exact_lead L R x y
  refine ⟨E,N,_,c,b,l,?_⟩
  rw [k]
  exact frame_lead f

theorem quadratic_escape (v : AlgebraicIndependent ℚ d) :
    ∃ (E N : M ℂ) (X : M F),
      critical (put (diagonal d) + parameter • put E + parameter^2 • put N) X ∧ ¬ low 0 X := by
  obtain ⟨E,N,X,c,b,_⟩ := quadratic_leading v
  exact ⟨E,N,X,c,b⟩

theorem not_integral (v : AlgebraicIndependent ℚ d) : ¬ EdIntegral (diagonal d) := by
  obtain ⟨E,N,X,c,b⟩ := quadratic_escape v
  exact fun a => b (a c (over_quad _ _ _))

end SP03.Series.DiagPole
end
