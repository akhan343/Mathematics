module
public import SP03.JetFourthActionOrth

/-! Expansion of the cleared quartic normal equation. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet.Action
open Matrix FiniteCore
set_option maxHeartbeats 4200000
variable {X U : H} {D V Q R S T A B A₂ B₂ A₃ B₃ A₄ B₄ : M}

def cross2 (A B V : M) := (1/2:ℂ) • (A*V + V*B)
def cross3 (A B A₂ B₂ V Q : M) :=
  (1/2:ℂ) • (A*Q + Q*B + A₂*V + V*B₂) + (1/4:ℂ) • (A*V*B)
def cross4 (A B A₂ B₂ A₃ B₃ V Q R : M) :=
  (1/2:ℂ) • (A*R + R*B + A₂*Q + Q*B₂ + A₃*V + V*B₃) +
    (1/4:ℂ) • (A*V*B₂ + A₂*V*B + A*Q*B)

theorem cleared_jet (j : Fourth U D V Q R S) (A B A₂ B₂ A₃ B₃ A₄ B₄ T : M) :
    Fourth ((1+quadTang A A₂ A₃ A₄)*U*(1+quadTang B B₂ B₃ B₄) -
      (1-quadTang A A₂ A₃ A₄)*(datum D+mono 4 T)*(1-quadTang B B₂ B₃ B₄))
      0 (V+A*D+D*B)
      (Q+A₂*D+D*B₂+cross2 A B V)
      (R+A₃*D+D*B₃+cross3 A B A₂ B₂ V Q)
      (S+A₄*D+D*B₄+cross4 A B A₂ B₂ A₃ B₃ V Q R - T) := by
  have l := quad_jet A A₂ A₃ A₄
  have r := quad_jet B B₂ B₃ B₄
  have e : Fourth (datum D + mono 4 T) D 0 0 0 T := by
    simp only [Fourth,mono_null,add_zero,sub_self]
    exact low_zero _
  have p := ((Fourth.identity.add l).mul j).mul (Fourth.identity.add r)
  have q := ((Fourth.identity.sub l).mul e).mul (Fourth.identity.sub r)
  convert p.sub q using 1
  all_goals
    simp only [cross2,cross3,cross4,add_zero,zero_add,sub_zero,zero_sub,Matrix.mul_zero,
      Matrix.one_mul,Matrix.mul_one,Matrix.mul_neg,Matrix.neg_mul,
      Matrix.add_mul,Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    module

theorem quad_rotate (k : critical U X) (x : low (-3) X) (j : Fourth U D V Q R S)
    (l : lie A) (l' : skew A) (r : lie B) (r' : skew B)
    (l₂ : lie A₂) (l₂' : skew A₂) (r₂ : lie B₂) (r₂' : skew B₂)
    (l₃ : lie A₃) (l₃' : skew A₃) (r₃ : lie B₃) (r₃' : skew B₃)
    (l₄ : lie A₄) (l₄' : skew A₄) (r₄ : lie B₄) (r₄' : skew B₄)
    (v : V+A*D+D*B=0)
    (q : Q+A₂*D+D*B₂+cross2 A B V=0)
    (w : R+A₃*D+D*B₃+cross3 A B A₂ B₂ V Q=0)
    (s : S+A₄*D+D*B₄+cross4 A B A₂ B₂ A₃ B₃ V Q R=T) :
    ∃ U' X' : H, critical U' X' ∧ low (-3) X' ∧ part (-3) X' = part (-3) X ∧
      low 5 (U'-(datum D+mono 4 T)) := by
  have f := cleared_jet j A B A₂ B₂ A₃ B₃ A₄ B₄ T
  rw [v,q,w,s,sub_self] at f
  exact lift_cleared k x (quad_lie l l₂ l₃ l₄) (quad_skew l' l₂' l₃' l₄') (quad_low _ _ _ _)
    (quad_lie r r₂ r₃ r₄) (quad_skew r' r₂' r₃' r₄') (quad_low _ _ _ _) f.zeros

#print axioms quad_rotate
end SP03.Series.Jet.Action
end
