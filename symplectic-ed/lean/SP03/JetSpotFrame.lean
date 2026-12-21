module
public import SP03.JetSpotTransfer

/-! The angular obstruction is nonzero for the actual symplectic frame. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3500000

open DiagPhase.FlowPole
variable {d : Idx 4 → ℂ} {V : ComplexMat 4} {u : ℂ}

theorem prepared (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) (r : SimpleCut d V u) :
    ∃ (L R : ComplexMat 4) (P : M ℂ) (q : B ℂ),
      DiagPole.Frame L R DiagPole.e ∧ Shape P ∧ (P 1 1).det ≠ 0 ∧ (P 1 1).trace ≠ 0 ∧
      diagonal d * R = L * join P ∧ L * DiagPole.lead ℂ * Rᵀ = AlgBridge.chart d Complex.I 1 u ∧
      P 2 1 * q = 1 ∧ P 2 2 = 0 ∧ axis P q ≠ 0 := by
  let x := 1-u^2
  let y := Complex.I*(1+u^2)
  let z := 2*u
  have c : x^2+y^2+z^2=0 := by
    unfold x y z
    rw [mul_pow,Complex.I_sq]
    ring
  obtain ⟨j,f,b,m⟩ := moving_good a h r
  let n := columnsN d x y z
  let v := columnsV d x y z
  let X := Fmat (aD d) (bD d) n
  let Y := Tmat (aD d) (bD d) n
  have g : X.det ≠ 0 := (det_F a j c).trans_ne f
  have t : Y.det ≠ 0 := (det_T a j c).trans_ne b
  have w : (X+Y).det-X.det-Y.det ≠ 0 := (det_mixed a j c).trans_ne m
  have s : X⁻¹ * X = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr g)
  have l := dual_columns a j c
  have k := l.frame s
  let D := DiagPole.double (aD d) (bD d)
  let P := coords (adapted (aD d) (bD d) n v X⁻¹) (right (aD d) (bD d) n v) D
  have y' : diagonal d = D := AlgBridge.diag_data d
  have e : P 1 1=Complex.I • (X⁻¹*Y) := center _ _ _ _ _
  obtain ⟨hd,ht⟩ := compression_regular g t w
  rw [← e] at hd ht
  obtain ⟨u₁,u₂,_⟩ := low_blocks l X⁻¹
  refine ⟨_,_,P,(-2:ℂ) • X⁻¹,k,l.shape s,hd,ht,?_,principal a j c X⁻¹,?_,u₂,?_⟩
  · rw [y']
    exact coords_eq k D
  · have i : P 2 1 = (-1/2:ℂ) • X := u₁
    rw [i,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      show (-1/2:ℂ) * -2 = 1 by norm_num,one_smul,mul_eq_one_comm.mp s]
  have i : X=(normalN x y z)ᵀ*(aD d*bD d)*normalN x y z := cross_P a _ _
  have p : P=reduced Complex.I (aD d*bD d) (aD d*aD d+bD d*bD d)
      (normalN x y z) (normalV x y z) X⁻¹ := reduced_eq a l s
  rw [p,i]
  exact angular a h r

#print axioms prepared

end SP03.Series.JetSpot
end
