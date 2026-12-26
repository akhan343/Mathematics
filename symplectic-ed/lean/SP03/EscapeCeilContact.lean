module
public import SP03.BoundaryRouteContact

/-! A cubic identity for the difference of two critical values. On a free
deformation this bounds the first exponent where two solutions separate. -/
@[expose] public section
noncomputable section
namespace SP03.Series.EscapeCeil
open Matrix BoundaryRoute Gauge.Plane.Pole
set_option maxHeartbeats 1200000

variable {m : ℕ}

section Field
variable {K : Type} [Field K] [CharZero K] {U X Z : Mat m K}

private theorem normal_pair (c : critical U X) (f : Sp Z) :
    2 * pairing (X-Z) (X-U) =
      ((X-Z)ᵀ * std m K * (X-Z) * residual U X).trace := by
  let A := (X-Z)ᵀ * std m K * X
  have b : (X-Z)ᵀ * std m K * (X-Z) = A - Aᵀ := by
    simp only [A,transpose_mul,transpose_sub,transpose_transpose,std_transpose,
      Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_sub,Matrix.sub_mul,
      ← Matrix.mul_assoc, show Xᵀ * std m K * X = _ from c.1,
      show Zᵀ * std m K * Z = _ from f]
    abel
  have s : X-U = std m K * X * residual U X := by
    obtain ⟨_,S,⟨k,e⟩,_⟩ := normal_iff.mp c
    rw [multiplier_extract c.1 e k,e,Matrix.mul_neg]
    abel
  have h := trace_transpose_mul A (residual U X)
  rw [show (residual U X)ᵀ = _ from (polynomial_system.mp c).2,
    Matrix.mul_neg,trace_neg] at h
  rw [b,Matrix.sub_mul,trace_sub,sub_eq_add_neg _ (Aᵀ * residual U X).trace,h,two_mul,s,pairing,
    ← Matrix.mul_assoc,← Matrix.mul_assoc]

/-- The defect of the secant and the change of the skew multiplier recover
the entire value gap, in any rank. -/
theorem cubic (c : critical U X) (f : critical U Z) :
    2 * (value U X - value U Z) =
      ((X-Z)ᵀ * std m K * (X-Z) * (residual U X - residual U Z)).trace := by
  have t : (Z-X)ᵀ * std m K * (Z-X) = (X-Z)ᵀ * std m K * (X-Z) := by
    rw [← neg_sub X Z,transpose_neg,Matrix.neg_mul,neg_mul_neg]
  have h := normal_pair f c.1
  rw [t] at h
  rw [Matrix.mul_sub,trace_sub,← normal_pair c f.1,← h]
  simp only [value,pairing,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub]
  have swap (A B : Mat m K) : (Aᵀ * B).trace = (Bᵀ * A).trace := by
    rw [← trace_transpose (Aᵀ * B),transpose_mul,transpose_transpose]
  rw [swap Z X,swap Z U,swap X U]
  ring
end Field

variable {p q r : ℚ} {X Y Z U : Mat m F} {d : Idx m → ℂ}

theorem multiplier_difference (U X Z : Mat m F) :
    residual U X - residual U Z =
      ((U-Z)ᵀ * (X-Z) - (X-Z)ᵀ * X) * std m F := by
  simp only [residual,transpose_sub,Matrix.sub_mul,Matrix.mul_sub]
  abel

theorem multiplier_low (u : low q U) (x : low q X) (z : low q Z) (b : low r (X-Z)) :
    low (q+r) (residual U X - residual U Z) := by
  rw [multiplier_difference]
  exact (((u.sub z).tr.mul b).sub (by rw [add_comm]; exact b.tr.mul x)).right jlow

theorem secant_nonzero (c : critical (BoundaryRoute.input d Y) X) (f : critical (BoundaryRoute.input d Y) Z)
    (j : low p Y) (v : 0 < p) (b : low r (X-Z)) (w : part r (X-Z) ≠ 0)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y)))) :
    part (r+p) ((X-Z)ᵀ * std m F * (X-Z) *
      (residual (BoundaryRoute.input d Y) X - residual (BoundaryRoute.input d Y) Z)) ≠ 0 := by
  have n := (contact c f j v b w h).1
  have y := congrArg (fun a : F => a.coeff (r+p)) (cubic c f)
  rw [two_mul,HahnSeries.coeff_add] at y
  have tr (A : Mat m F) : (A.trace).coeff (r+p) = (part (r+p) A).trace := by
    simp only [trace,diag_apply,HahnSeries.coeff_sum]; rfl
  intro k
  rw [tr,k,trace_zero] at y
  exact n (add_self_eq_zero.mp y)

/-- With input perturbation of order p, distinct solutions bounded below
by q ≤ 0 must differ by exponent (p-q)/2 at the latest. -/
theorem first_difference (c : critical (BoundaryRoute.input d Y) X) (f : critical (BoundaryRoute.input d Y) Z)
    (j : low p Y) (v : 0 < p) (b : low r (X-Z)) (w : part r (X-Z) ≠ 0)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y))))
    (t : q ≤ 0) (x : low q X) (z : low q Z) : r ≤ (p-q)/2 := by
  have u : low q (BoundaryRoute.input d Y) := ((datum_low _).add (j.mono v.le)).mono t
  have y := ((b.tr.right jlow).mul b).mul (multiplier_low u x z b)
  by_contra! a
  exact secant_nonzero c f j v b w h (low_iff.mp y _ (by linarith))

theorem unique (c : critical (BoundaryRoute.input d Y) X) (f : critical (BoundaryRoute.input d Y) Z)
    (j : low p Y) (v : 0 < p)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y))))
    (t : q ≤ 0) (x : low q X) (z : low q Z)
    (agree : ∀ r ≤ (p-q)/2, part r X = part r Z) : X = Z := by
  by_contra e
  obtain ⟨r,b,w⟩ := leading (sub_ne_zero.mpr e)
  exact w (by rw [part_sub,agree _ (first_difference c f j v b w h t x z),sub_self])

#print axioms cubic
#print axioms first_difference
#print axioms unique

end SP03.Series.EscapeCeil
end
