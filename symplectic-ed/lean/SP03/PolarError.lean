module
public import SP03.PolarShift

/-! A bound on the error in the transported symplectic action. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Polar
open Matrix Gauge.Plane.Pole
variable {m : ℕ} {U X V : Mat m F} {D W P Q : ComplexMat m} {q g : ℚ}

theorem bound_error (l : low q X) (w : part q X=W) (a : P*W+Wᵀ*Q=1)
    {E : Mat m F} (h : E*datum P*datum W=0) (b : low g (E*Xᵀ)) :
    low (g-q) E := by
  by_contra e
  have n : E≠0 := by rintro rfl; exact e (low_iff.mpr fun _ _ => part_zero _)
  obtain ⟨t,k,j⟩ := leading n
  have u : t<g-q := lt_of_not_ge fun v => e (k.mono v)
  have d := congrArg (part t) h
  rw [right_part (k.right (datum_low P)) (datum_low W),right_part k (datum_low P),
    part_data,part_data,part_zero] at d
  have c := low_iff.mp b (t+q) (by linarith)
  rw [part_mul k l.tr,part_transpose,w] at c
  apply j
  rw [← Matrix.mul_one (part t E),← a,Matrix.mul_add,← Matrix.mul_assoc,d,
    ← Matrix.mul_assoc,c,zero_mul,zero_add]

theorem error_identity {K : Type} [Field K] {Y S : Mat m K}
    (s : Y*std m K*Yᵀ=S) (R : Mat m K) :
    let E := Y*std m K-R*Y
    E*std m K*Eᵀ=
      (S + R*S*Rᵀ) + ((Y*Yᵀ)*Rᵀ-R*(Y*Yᵀ)) := by
  dsimp only
  rw [transpose_sub,transpose_mul,transpose_mul,std_transpose,Matrix.neg_mul,
    Matrix.sub_mul,Matrix.mul_assoc Y,std_square,Matrix.mul_neg,Matrix.mul_one]
  have u : R*Y*std m K*Yᵀ*Rᵀ=R*S*Rᵀ := by
    rw [Matrix.mul_assoc R,Matrix.mul_assoc R,s]
  have z : R*Y*std m K*(std m K*Yᵀ)= -(R*Y*Yᵀ) := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (R*Y),std_square,Matrix.mul_neg,
      Matrix.mul_one,Matrix.neg_mul]
  rw [Matrix.sub_mul,Matrix.neg_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_neg,
    Matrix.mul_neg,z,← Matrix.mul_assoc Y,← Matrix.mul_assoc Y,s,
    ← Matrix.mul_assoc _ Yᵀ,u,← Matrix.mul_assoc R]
  abel

theorem gram_action {R S : Mat m F} (s : X*std m F*Xᵀ=S) (i : low 0 S)
    (l : low q X) (w : part q X=W) (a : P*W+Wᵀ*Q=1)
    (h : (X*std m F-R*X)*datum P*datum W=0) (v : low 0 R)
    (b : low g (X*Xᵀ)) (n : g<0) (t : q+q<g) :
    part 0 R * part g (X*Xᵀ) = part g (X*Xᵀ) * (part 0 R)ᵀ := by
  have e : low g ((X*std m F-R*X)*Xᵀ) := by
    rw [Matrix.sub_mul,s,Matrix.mul_assoc R]
    exact (i.mono n.le).sub (v.left b)
  have u := bound_error l w a h e
  have d := low_iff.mp ((u.right jlow).mul u.tr) g (by linarith)
  have z := i.add ((v.right i).right v.tr)
  change part g ((X*std m F-R*X)*std m F*(X*std m F-R*X)ᵀ)=0 at d
  rw [error_identity s R,part_add,low_iff.mp z g n,zero_add,part_sub,
    right_part b v.tr,left_part v b,part_transpose,sub_eq_zero] at d
  exact d.symm

end SP03.Series.Polar
end
