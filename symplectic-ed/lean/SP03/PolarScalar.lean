module
public import SP03.PolarSpectrum

/-! An anticommutator test for the absence of a Gram intertwiner. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Polar
open Matrix Gauge.Plane.Pole
variable {m : ℕ} {U X V : Mat m F} {D W P Q : ComplexMat m} {q g : ℚ}

theorem supported (f : Full W) {H : ComplexMat m} (s : Hᵀ=H) (z : H*W=0) :
    ∃ A, H=W*A := by
  obtain ⟨A,B,a⟩ := f
  have e := congrArg Matrix.transpose z
  rw [transpose_mul,s,transpose_zero] at e
  refine ⟨A*H,?_⟩
  have b := congrArg (fun Z => Z*H) a
  simpa only [Matrix.add_mul,Matrix.mul_assoc,e,Matrix.mul_zero,add_zero,Matrix.one_mul]
    using b.symm

def mixed (R : ComplexMat m) := std m ℂ*R+R*std m ℂ

theorem reverse {R H : ComplexMat m}
    (j : H*std m ℂ=std m ℂ*H) (r : R*H=H*Rᵀ) :
    mixed R*H= -(H*(mixed R)ᵀ) := by
  simp only [mixed,transpose_add,transpose_mul,std_transpose,Matrix.add_mul,Matrix.mul_add,
    Matrix.neg_mul,Matrix.mul_neg,neg_add,neg_neg]
  rw [Matrix.mul_assoc,r,← Matrix.mul_assoc,← j,Matrix.mul_assoc R,← j,
    ← Matrix.mul_assoc R,r,Matrix.mul_assoc,Matrix.mul_assoc,add_comm]

theorem scalar_test (f : Full W) (a : W*P*W=W) (u : P*W+Wᵀ*Q=1)
    {d : ℂ} (n : d≠0) (h : mixed (W*std m ℂ*P)*W=d • W) : Rigid W := by
  refine ⟨P,Q,a,u,?_⟩
  intro H s z j r
  obtain ⟨A,b⟩ := supported f s z
  have v : mixed (W*std m ℂ*P)*H=d • H := by
    rw [b,← Matrix.mul_assoc,h,Matrix.smul_mul]
  have t := congrArg Matrix.transpose v
  rw [transpose_mul,transpose_smul,s] at t
  have y := reverse j r
  rw [v,t] at y
  ext i k
  have p := congrArg (fun B => B i k) y
  rw [Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul] at p
  exact (mul_eq_zero.mp (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp p))).resolve_left n

theorem diagonal_gram {d : Idx m → ℂ} (a : AlgebraicIndependent ℚ d) :
    SimpleGram (diagonal d) := by
  obtain ⟨n,h,_⟩ := Gauge.Plane.distinct_data a
  constructor
  · rw [isUnit_iff_ne_zero,det_diagonal,Finset.prod_ne_zero_iff]
    exact fun _ _ => n _
  · rw [diagonal_transpose,diagonal_mul_diagonal,charpoly_diagonal,
      Polynomial.separable_prod_X_sub_C_iff]
    exact h

end SP03.Series.Polar
end
