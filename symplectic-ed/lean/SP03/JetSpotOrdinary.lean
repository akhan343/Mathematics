module
public import SP03.JetSpotLift
public import SP03.JetHalfHit

/-! Transfer from the rational angular equation to half-order poles. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3500000

open DiagPhase DiagPhase.FlowPole

variable {d : Idx 4 → ℂ} {u : ℂ} {V : ComplexMat 4}
theorem to_frame (a : AlgebraicIndependent ℚ d) (j : 1-u^2≠0)
    (g : (fx d u).det≠0) :
    ∃ (L R : ComplexMat 4), DiagPole.Frame L R DiagPole.e ∧ Shape (px d u) ∧
      diagonal d * R = L * join (px d u) ∧
      L * DiagPole.lead ℂ * Rᵀ = AlgBridge.chart d Complex.I 1 u ∧
      px d u 2 1 * qx d u = 1 ∧ px d u 2 2 = 0 := by
  let x := 1-u^2
  let y := Complex.I*(1+u^2)
  let z := 2*u
  have c : x^2+y^2+z^2=0 := by
    unfold x y z
    rw [mul_pow,Complex.I_sq]
    ring
  let n := columnsN d x y z
  let v := columnsV d x y z
  let X := Fmat (aD d) (bD d) n
  have i : X=fx d u := cross_P a (nx u) (nx u)
  have s : sx d u * X = 1 := by
    rw [i]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr g)
  have l := dual_columns a j c
  have k := l.frame s
  let D := DiagPole.double (aD d) (bD d)
  let P := coords (adapted (aD d) (bD d) n v (sx d u)) (right (aD d) (bD d) n v) D
  have e : P=px d u := reduced_eq a l s
  have y' : diagonal d = D := AlgBridge.diag_data d
  obtain ⟨u₁,u₂,_⟩ := low_blocks l (sx d u)
  rw [← e]
  refine ⟨_,_,k,l.shape s,?_,principal a j c (sx d u),?_,u₂⟩
  · rw [y']
    exact coords_eq k D
  have m : P 2 1 = (-1/2:ℂ) • X := u₁
  rw [m,qx,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    show (-1/2:ℂ) * -2 = 1 by norm_num,one_smul,mul_eq_one_comm.mp s]

theorem Station.hit (w : Station d u) (a : AlgebraicIndependent ℚ d)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (r : pairing (AlgBridge.chart d Complex.I 1 u) V ≠ 0) :
    Hit (ray d V) (-1/2) (AlgBridge.chart d Complex.I 1 u) := by
  obtain ⟨L,R,f,s,k,t,q,z⟩ := to_frame a w.chart w.detF
  rw [← t] at r ⊢
  exact half_hit f s w.det w.trace k q z w.stationary w.skew w.slope h r

#print axioms to_frame
#print axioms Station.hit

end SP03.Series.JetSpot
end
