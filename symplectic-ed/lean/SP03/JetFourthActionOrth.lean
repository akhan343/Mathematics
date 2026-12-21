module
public import SP03.JetFourthActionJet
public import SP03.JetLift

/-! Clearing both denominators of a two-sided orthogonal Cayley action. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet.Action
open Matrix FiniteCore
set_option maxHeartbeats 3500000
variable {X Y U Z H₁ H₂ : H} {D V Q R T A B A₂ B₂ A₃ B₃ A₄ B₄ : M}

def quadTang (A A₂ A₃ A₄ : M) :=
  tangent 1 A + tangent 2 A₂ + tangent 3 A₃ + tangent 4 A₄

theorem lie_plus (x : lie X) (y : lie Y) : lie (X+Y) := by
  unfold lie at *
  rw [transpose_add,Matrix.add_mul,Matrix.mul_add,add_add_add_comm,x,y,add_zero]

theorem quad_lie (l : lie A) (l₂ : lie A₂) (l₃ : lie A₃) (l₄ : lie A₄) :
    lie (quadTang A A₂ A₃ A₄) :=
  lie_plus (lie_plus (lie_plus (tangent_lie 1 l) (tangent_lie 2 l₂)) (tangent_lie 3 l₃))
    (tangent_lie 4 l₄)

theorem quad_skew (l : skew A) (l₂ : skew A₂) (l₃ : skew A₃) (l₄ : skew A₄) :
    skew (quadTang A A₂ A₃ A₄) := by
  simp only [quadTang,skew,transpose_add,tangent_skew 1 l,tangent_skew 2 l₂,
    tangent_skew 3 l₃,tangent_skew 4 l₄,neg_add]

theorem quad_low (A A₂ A₃ A₄ : M) : low 1 (quadTang A A₂ A₃ A₄) :=
  (((mono_low 1 _).add ((mono_low 2 _).mono (by norm_num))).add
    ((mono_low 3 _).mono (by norm_num))).add ((mono_low 4 _).mono (by norm_num))

theorem quad_jet (A A₂ A₃ A₄ : M) :
    Fourth (quadTang A A₂ A₃ A₄) 0 ((1/2:ℂ) • A) ((1/2:ℂ) • A₂)
      ((1/2:ℂ) • A₃) ((1/2:ℂ) • A₄) := by
  rw [Fourth,show datum (0:M)=0 from mono_null 0,zero_add,one_div,
    quadTang,tangent,tangent,tangent,tangent,sub_self]
  exact low_zero _

theorem lift_orth (l : lie H₁) (s : skew H₁) (m : low 1 H₁) :
    ∃ P Z : H, Sp P ∧ Pᵀ*P=1 ∧ low 1 (P-1) ∧ low 0 Z ∧
      (1-H₁)*Z=1 ∧ (1-H₁)*P=1+H₁ ∧ P*(1-H₁)=1+H₁ := by
  obtain ⟨Z,t,v⟩ := DiagPhase.small_inverse m
  have c : (1-H₁)*(1+H₁) = (1+H₁)*(1-H₁) := by
    simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
    abel
  refine ⟨move H₁ Z,Z,DiagPhase.cayley_sp l t,duality s t t,(estimate m t v).1,v,t,?_,?_⟩
  · rw [move,← Matrix.mul_assoc,c,Matrix.mul_assoc,t,Matrix.mul_one]
  rw [move,Matrix.mul_assoc,mul_eq_one_comm.mp t,Matrix.mul_one]

theorem lift_cleared (k : critical U X) (x : low (-3) X)
    (l : lie H₁) (s : skew H₁) (m : low 1 H₁)
    (l' : lie H₂) (s' : skew H₂) (m' : low 1 H₂)
    (c : low 5 ((1+H₁)*U*(1+H₂) - (1-H₁)*Z*(1-H₂))) :
    ∃ U' X' : H, critical U' X' ∧ low (-3) X' ∧ part (-3) X' = part (-3) X ∧ low 5 (U'-Z) := by
  obtain ⟨P,J,p,n,a,b,u,r,_⟩ := lift_orth l s m
  obtain ⟨Y,K,y,t,f,g,v,_,w⟩ := lift_orth l' s' m'
  have j := a.mul x
  rw [Matrix.sub_mul,Matrix.one_mul] at j
  have h := agree (a:=1) (by norm_num) x (by rw [add_comm (-3:ℚ)]; exact j)
  have h₂ := h.1.mul f
  rw [Matrix.mul_sub,Matrix.mul_one] at h₂
  have h₃ := agree (a:=1) (by norm_num) h.1 h₂
  refine ⟨_,_,critical_right (critical_orthogonal k p n) y t,h₃.1,h₃.2.trans h.2,?_⟩
  have e : (1+H₁)*U*(1+H₂) - (1-H₁)*Z*(1-H₂) =
      (1-H₁)*(P*U*Y-Z)*(1-H₂) := by
    rw [← r,← w]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [e] at c
  have q := (b.left c).right g
  simp only [Matrix.mul_assoc, v, Matrix.mul_one] at q
  rwa [← Matrix.mul_assoc, mul_eq_one_comm.mp u,Matrix.one_mul, ← Matrix.mul_assoc] at q

end SP03.Series.Jet.Action
end
