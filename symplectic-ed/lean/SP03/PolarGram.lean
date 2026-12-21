module
public import SP03.PolarError

/-! The leading Gram coefficient intertwines two actions. This applies to the group and the cone. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Polar
open Matrix Gauge.Plane.Pole
variable {m : ℕ} {U X V : Mat m F} {D W P Q : ComplexMat m} {q g : ℚ}

/-- An isotropic image containing its orthogonal complement. -/
def Full (W : ComplexMat m) := ∃ A B, W*A+B*Wᵀ=1

theorem kill (f : Full W) (i : Wᵀ*std m ℂ*W=0)
    {H : ComplexMat m} (k : H*std m ℂ*W=0) : H*W=0 := by
  obtain ⟨A,B,a⟩ := f
  have r : W*A*(std m ℂ*W)=std m ℂ*W := by
    have z := congrArg (fun X => X*(std m ℂ*W)) a
    rw [Matrix.mul_assoc] at i
    simpa only [Matrix.add_mul,Matrix.mul_assoc,i,Matrix.mul_zero,add_zero,
      Matrix.one_mul] using z
  have e : H*std m ℂ*(std m ℂ*W)=0 := by
    rw [← r,← Matrix.mul_assoc,← Matrix.mul_assoc _ W A,k,Matrix.zero_mul,Matrix.zero_mul]
  rwa [← Matrix.mul_assoc,Matrix.mul_assoc H,std_square,Matrix.mul_neg,Matrix.mul_one,
    Matrix.neg_mul,neg_eq_zero] at e

theorem kill_gram (l : low q X) (w : part q X=W)
    (f : Full W) (i : Wᵀ*std m ℂ*W=0)
    (s : low 0 (Xᵀ*std m F*X)) (b : low g (X*Xᵀ)) (n : g<0) :
    part g (X*Xᵀ)*W=0 := by
  apply kill f i
  have e := low_iff.mp (l.right s) (g+q) (by linarith)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,part_mul (b.right jlow) l,
    right_part b jlow,jpart,w] at e
  exact e

/-- In the absence of a nonzero intertwiner, the Gram matrix
cannot have a worse pole than the matrix itself. -/
def Rigid (W : ComplexMat m) :=
  ∃ P Q, W*P*W=W ∧ P*W+Wᵀ*Q=1 ∧ ∀ H : ComplexMat m,
    Hᵀ=H → H*W=0 → H*std m ℂ=std m ℂ*H →
    (W*std m ℂ*P)*H=H*(W*std m ℂ*P)ᵀ → H=0

structure Family (U X : Mat m F) : Prop where
  bounded : low 0 U
  col : low 0 (Xᵀ*std m F*X)
  row : low 0 (X*std m F*Xᵀ)
  right : Balance ((U-X)ᵀ*X)
  left : Balance ((U-X)*Xᵀ)

theorem gram_bound (c : Family U X) (l : low q X) (w : part q X=W) (n : q<0)
    (i : Wᵀ*std m ℂ*W=0) (f : Full W) (z : W*Wᵀ=0)
    (a : Rigid W) : low q (X*Xᵀ) := by
  by_contra e
  have v : X*Xᵀ≠0 := by
    intro u
    exact e (low_iff.mpr fun _ _ => by rw [u,part_zero])
  obtain ⟨g,b,k⟩ := leading v
  have t : g<q := lt_of_not_ge fun h => e (b.mono h)
  have d : q+q<g := by
    apply lt_of_not_ge
    intro h
    apply k
    rw [part_product_le l l.tr h,part_transpose,w,z,ite_self]
  obtain ⟨P,Q,u,r,h⟩ := a
  obtain ⟨R,p,y,j⟩ := lift_action l w u
  have o := gram_action rfl c.row l w r j p b (t.trans n) d
  rw [y] at o
  have sy : (part g (X*Xᵀ))ᵀ=part g (X*Xᵀ) := by
    rw [← part_transpose,transpose_mul,transpose_transpose]
  apply k
  refine h _ sy (kill_gram l w f i c.col b (t.trans n)) ?_ o
  have e' := c.left
  rw [Matrix.sub_mul] at e'
  have ht := lead_bal e' (((c.bounded.left l.tr).mono t.le).sub b)
  simpa only [Balance,part_sub,low_iff.mp (c.bounded.left l.tr) _ t,zero_sub,
    transpose_neg,Matrix.mul_neg,Matrix.neg_mul,neg_inj,sy] using ht

end SP03.Series.Polar
end
