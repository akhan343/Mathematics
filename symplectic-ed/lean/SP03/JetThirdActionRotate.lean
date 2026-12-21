module
public import SP03.JetThirdActionStretch

/-! Third-order effect of orthogonal symplectic rotations when the
linear coefficient vanishes. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet.Action
open Matrix FiniteCore
set_option maxHeartbeats 3000000
variable {X Y U P : H} {D V W Q R C E T A B : M}

def radial (D Q A B : M) :=
  Q - (1/2:ℂ) • (A*A*D) - A*D*B - (1/2:ℂ) • (D*B*B)

def cubic (D E R A B : M) :=
  R + A*E + E*B + (1/4:ℂ) • (A*A*A*D + D*B*B*B) +
    (1/2:ℂ) • (A*A*D*B + A*D*B*B)

theorem cubic_rotate (k : critical U X) (x : Shell X W C) (j : Third U D V Q R)
    (a : lie A) (a₁ : skew A) (b : lie B) (b₁ : skew B) (z : V+A*D+D*B = 0) :
    ∃ U' X' : H, critical U' X' ∧ Shell X' W (C+A*W+W*B) ∧
      Third U' D 0 (radial D Q A B) (cubic D (radial D Q A B) R A B) := by
  obtain ⟨P,p,f,r⟩ := orthogonal_third a a₁
  obtain ⟨Y,y,g,t⟩ := orthogonal_third b b₁
  refine ⟨_,_,critical_right (critical_orthogonal k p f) y g,
    (x.left r.second.jet).right t.second.jet,?_⟩
  have e := (r.mul j).mul t
  have u : V = -(A*D+D*B) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc,z])
  simp only [Matrix.one_mul,Matrix.mul_one] at e
  convert e using 1
  all_goals
    simp only [cubic, radial, u, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    module

theorem cubic_rotate_two (k : critical U X) (x : low 0 (X-mono (-1) W)) (j : Third U D 0 Q R)
    (a : lie A) (a₁ : skew A) (b : lie B) (b₁ : skew B) (z : Q+A*D+D*B = 0) :
    ∃ U' X' : H, critical U' X' ∧ low 0 (X'-mono (-1) W) ∧ Third U' D 0 0 R := by
  obtain ⟨P,p,f,r⟩ := orthogonal_two a a₁
  obtain ⟨Y,y,g,t⟩ := orthogonal_two b b₁
  refine ⟨_,_,critical_right (critical_orthogonal k p f) y g,
    pole_right (pole_left x r.second.first_id) t.second.first_id,?_⟩
  have e := (r.mul j).mul t
  simpa only [Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
    add_comm (A*D) Q,z] using e

theorem cubic_rotate_three (k : critical U X) (x : low 0 (X-mono (-1) W)) (j : Third U D 0 0 R)
    (a : lie A) (a₁ : skew A) (b : lie B) (b₁ : skew B) :
    ∃ U' X' : H, critical U' X' ∧ low (-1) X' ∧ part (-1) X' = W ∧
      low 4 (U'-(datum D + mono 3 (R+A*D+D*B))) := by
  obtain ⟨P,p,f,r⟩ := orthogonal_three a a₁
  obtain ⟨Y,y,g,t⟩ := orthogonal_three b b₁
  have l := pole_right (pole_left x r.second.first_id) t.second.first_id
  refine ⟨_,_,critical_right (critical_orthogonal k p f) y g,pole_low l,pole_part l,?_⟩
  have e := (r.mul j).mul t
  simpa only [Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
    add_comm (A*D) R,Third,mono_null] using e

end SP03.Series.Jet.Action
end
