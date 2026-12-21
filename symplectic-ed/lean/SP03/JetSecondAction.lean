module
public import SP03.JetSecondActionStretch

/-! The two successive frame motions, including the cancellation of the
linear coefficient and all contributions to the quadratic coefficient. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix FiniteCore Action
set_option maxHeartbeats 2500000
variable {X U : H} {D V W Q C A B T A' B' T' : M}

namespace Action

theorem rotate_second (h : critical U X) (x : low 0 (X-mono (-1) W))
    (j : Second U D V Q) (a : lie A) (a₁ : skew A) (b : lie B) (b₁ : skew B) :
    ∃ U' X' : H, critical U' X' ∧ low 0 (X'-mono (-1) W) ∧
      Second U' D (V+A*D+D*B)
        (Q+A*V+V*B+(1/2:ℂ) • (A*A*D)+A*D*B+(1/2:ℂ) • (D*B*B)) := by
  obtain ⟨P,p,f,r⟩ := orthogonal_second a a₁
  obtain ⟨Y,y,g,t⟩ := orthogonal_second b b₁
  refine ⟨_,_,critical_right (critical_orthogonal h p f) y g,
    pole_right (pole_left x r.first_id) t.first_id,?_⟩
  have e := (r.mul j).mul t
  simp only [Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul] at e
  convert e using 1
  · abel
  rw [one_div, Matrix.mul_assoc D]
  abel

theorem rotate_late (h : critical U X) (x : low 0 (X-mono (-1) W))
    (j : Second U D V Q) (a : lie A) (a₁ : skew A) (b : lie B) (b₁ : skew B) :
    ∃ U' X' : H, critical U' X' ∧ low 0 (X'-mono (-1) W) ∧
      Second U' D V (Q+A*D+D*B) := by
  obtain ⟨P,p,f,r⟩ := orthogonal_late a a₁
  obtain ⟨Y,y,g,t⟩ := orthogonal_late b b₁
  refine ⟨_,_,critical_right (critical_orthogonal h p f) y g,
    pole_right (pole_left x r.first_id) t.first_id,?_⟩
  have e := (r.mul j).mul t
  simp only [Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero] at e
  rwa [add_comm (A*D)] at e

theorem half_twice (M₀ : M) : (1/2:ℂ) • M₀ + (1/2:ℂ) • M₀ = M₀ := by
  rw [← add_smul, show (1/2:ℂ)+1/2=1 by norm_num, one_smul]

theorem stationary (z : V+A*D+D*B=0) (R : M) :
    R+A*V+V*B+(1/2:ℂ) • (A*A*D)+A*D*B+(1/2:ℂ) • (D*B*B) =
      R-(1/2:ℂ) • (A*A*D)-A*D*B-(1/2:ℂ) • (D*B*B) := by
  have w : V = -(A*D+D*B) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc,z])
  rw [w,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_add,Matrix.add_mul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc]
  have p := half_twice (A*A*D)
  have q := half_twice (D*B*B)
  nth_rw 1 [← p]
  nth_rw 1 [← q]
  abel

end Action

theorem second_action (k : critical U X)
    (x : low 1 (X-(mono (-1) W + datum C))) (j : low 3 (U-(datum D + mono 1 V + mono 2 Q)))
    (a : lie A) (a₁ : skew A) (b : lie B) (b₁ : skew B) (s : lie T) (s₁ : Tᵀ=T) :
    ∃ U' X' : H, critical U' X' ∧ low 0 (X'-mono (-1) W) ∧
      Second U' D (V+T*W+A*D+D*B)
        (Q+T*C-(1/2:ℂ) • (T*D)+A*(V+T*W)+(V+T*W)*B+
          (1/2:ℂ) • (A*A*D)+A*D*B+(1/2:ℂ) • (D*B*B)) := by
  obtain ⟨_,_,p,y,f⟩ := symmetric_second k x j s s₁
  exact rotate_second p y f a a₁ b b₁

theorem adjust_second (k : critical U X)
    (x : low 0 (X - mono (-1) W)) (j : Second U D V Q)
    (a : lie A) (a₁ : skew A) (b : lie B) (b₁ : skew B) (s : lie T) (s₁ : Tᵀ=T) :
    ∃ U' X' : H, critical U' X' ∧ low (-1) X' ∧ part (-1) X' = W ∧
      Second U' D V (Q+T*W+A*D+D*B) := by
  obtain ⟨_,_,p,y,f⟩ := symmetric_late k x j s s₁
  obtain ⟨_,_,m,u,r⟩ := rotate_late p y f a a₁ b b₁
  exact ⟨_,_,m,pole_low u,pole_part u,r⟩

theorem second_zero (k : critical U X)
    (x : low 1 (X-(mono (-1) W + datum C))) (j : low 3 (U-(datum D + mono 1 V + mono 2 Q)))
    (a : lie A) (a₁ : skew A) (b : lie B) (b₁ : skew B) (s : lie T) (s₁ : Tᵀ=T)
    (a' : lie A') (a₂ : skew A') (b' : lie B') (b₂ : skew B') (s' : lie T') (s₂ : T'ᵀ=T')
    (z : V+T*W+A*D+D*B=0) :
    ∃ U' X' : H, critical U' X' ∧ low (-1) X' ∧ part (-1) X' = W ∧
      low 3 (U'-(datum D + mono 2
        (Q+T*C-(1/2:ℂ) • (T*D)-(1/2:ℂ) • (A*A*D)-A*D*B-(1/2:ℂ) • (D*B*B)+T'*W+A'*D+D*B'))) := by
  obtain ⟨_,_,p,y,f⟩ := second_action k x j a a₁ b b₁ s s₁
  rw [z,Action.stationary z] at f
  obtain ⟨U',X',m,u,r,w⟩ := adjust_second p y f a' a₂ b' b₂ s' s₂
  rw [Second, mono_null, add_zero] at w
  exact ⟨U',X',m,u,r,w⟩

#print axioms second_action
#print axioms second_zero

end SP03.Series.Jet
end
