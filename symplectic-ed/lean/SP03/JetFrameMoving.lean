module
public import SP03.JetFrameConic
public import SP03.FlowRayPencil

/-! Every simple moving direction on a free ray occurs on an exact
special quadratic deformation at the same diagonal. The deformation
need not have the given free velocity. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix BoundaryRoute DiagPhase DiagPhase.FlowPole Gauge.Plane.Pole
set_option maxHeartbeats 3000000
variable {d : Idx 4 → ℂ} {V : ComplexMat 4} {u : ℂ}

theorem moving_derivation (a : AlgebraicIndependent ℚ d) (h : FreeRay d V)
    (v : SimpleCut d V u) : ∃ δ : Derivation ℚ ℂ ℂ, (∀ i, δ (d i)=0) ∧ δ (u^2) ≠ 0 := by
  obtain ⟨δ,r,l⟩ := vary (h.joint a) (Matrix.single (.inl 3) (.inl 0) 1)
  have A : δ (topCoeff d V false Complex.I 1)=0 :=
    (BoundaryRoute.slope δ r l Complex.I_mul_I (one_pow 2) false (by simp) (fixed_I δ) (by simp)).trans
      (cutA_zero a)
  have C : δ (bottom d V false Complex.I 1)=0 :=
    (BoundaryRoute.slope δ r l Complex.I_mul_I (one_pow 2) false (by simp) (fixed_I δ) (by simp)).trans
      (cutC_zero a)
  have B : δ (middle d V false Complex.I 1)≠0 := by
    rw [middle,BoundaryRoute.slope δ r l Complex.I_mul_I (one_pow 2) false (by simp) (by simp) (by simp)]
    exact cutB_nonzero a
  have n : u ≠ 0 := by
    intro z
    have k := v.2.2
    exact bottom_nonzero a h (by simpa [z] using k)
  refine ⟨δ,r,?_⟩
  have y : δ u ≠ 0 := by
    intro z
    have k := congrArg δ v.2.2
    have two : δ 2 = 0 := by rw [← one_add_one_eq_two,map_add]; simp
    simp [sq,Derivation.leibniz,z,A,C,two] at k
    exact B (k.resolve_left n)
  rw [sq,Derivation.leibniz,smul_eq_mul]
  exact fun z => mul_ne_zero n y (add_self_eq_zero.mp z)

theorem avoid_form {t a b : ℂ} (δ : Derivation ℚ ℂ ℂ) (k : δ t≠0)
    (x : δ a=0) (y : δ b=0) (z : a≠0) :
    a * (1-t)^2 + b * (Complex.I*(1+t))^2 ≠ 0 := by
  have m : 1-t ≠ 0 := fun u => k (by rw [← sub_eq_zero.mp u]; simp)
  intro w
  rw [mul_pow,Complex.I_sq] at w
  have r := congrArg δ w
  simp [sq,Derivation.leibniz,x,y] at r
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (show (4:ℂ)≠0 by norm_num) z) m) k
  linear_combination 2 * δ t * w - (1+t) * r

theorem moving_good (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) (v : SimpleCut d V u) :
    let x := 1-u^2
    let y := Complex.I*(1+u^2)
    x≠0 ∧ evaluate (DiagPhase.data d).f x y ≠ 0 ∧ evaluate (DiagPhase.data d).q x y ≠ 0 ∧
      evaluate (DiagPhase.data d).m x y ≠ 0 := by
  obtain ⟨δ,r,k⟩ := moving_derivation a h v
  obtain ⟨_,_,_,_,f,q,m⟩ := DiagPhase.Data.check (DiagPhase.generic a)
  have nz {p : DiagPhase.Form ℂ} (v : avoid (DiagPhase.data d).quad p ≠ 0) : p.1 ≠ 0 := by
    intro y
    exact v (by simp [avoid,y])
  refine ⟨fun g => k (by rw [← sub_eq_zero.mp g]; simp),?_,?_,?_⟩
  · exact avoid_form δ k (by simp [DiagPhase.data,disc,Derivation.leibniz,r])
      (by simp [DiagPhase.data,disc,Derivation.leibniz,r]) (nz f)
  · exact avoid_form δ k (by simp [DiagPhase.data,disc,sq,Derivation.leibniz,r])
      (by simp [DiagPhase.data,disc,sq,Derivation.leibniz,r]) (nz q)
  exact avoid_form δ k (by simp [DiagPhase.data,mix,disc,sq,Derivation.leibniz,r])
    (by simp [DiagPhase.data,mix,disc,sq,Derivation.leibniz,r]) (nz m)

theorem moving_realizes (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) (v : SimpleCut d V u) :
    DiagPole.Realizes d (AlgBridge.chart d Complex.I 1 u) := by
  obtain ⟨x,f,q,m⟩ := moving_good a h v
  apply conic_realizes a x _ f q m
  rw [mul_pow,Complex.I_sq]
  ring

#print axioms moving_realizes

end SP03.Series.JetFrame
end
