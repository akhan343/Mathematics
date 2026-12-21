module
public import SP03.JetThirdActionRotate

/-! Cubic jet of a critical pair after cancelling two lower orders by
stretching on the left and applying two-sided orthogonal motions. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix Action
set_option maxHeartbeats 3000000
variable {X U : H} {D W K E V Q R A B C A' B' C' A'' B'' C'' : M}

def secondTerm (D Q A B C : M) := radial D (Q-(1/2:ℂ) • (C*D)) A B

def thirdTerm (D W K E V Q R A B C C' : M) :=
  cubic D (secondTerm D Q A B C) (R+C*(E-(1/2:ℂ) • V)) A B +
    C'*(K+A*W+W*B-(1/2:ℂ) • D)

theorem third_zero (k : critical U X)
    (x : low 2 (X-(mono (-1) W + datum K + mono 1 E)))
    (j : low 4 (U-(datum D + mono 1 V + mono 2 Q + mono 3 R)))
    (a : lie A) (a₁ : skew A) (b : lie B) (b₁ : skew B) (s : lie C) (s₁ : Cᵀ=C)
    (a' : lie A') (a₂ : skew A') (b' : lie B') (b₂ : skew B') (s' : lie C') (s₂ : C'ᵀ=C')
    (a'' : lie A'') (a₃ : skew A'') (b'' : lie B'') (b₃ : skew B'') (s'' : lie C'') (s₃ : C''ᵀ=C'')
    (m : C*K=0) (z : V+C*W+A*D+D*B=0)
    (z' : secondTerm D Q A B C + C'*W + A'*D + D*B' = 0) :
    ∃ U' X' : H, critical U' X' ∧ low (-1) X' ∧ part (-1) X' = W ∧
      low 4 (U'-(datum D + mono 3
        (thirdTerm D W K E V Q R A B C C' + C''*W + A''*D + D*B''))) := by
  obtain ⟨_,_,p,y,f⟩ := cubic_stretch k x j s s₁ m
  obtain ⟨_,_,q,u,g⟩ := cubic_rotate p y f a a₁ b b₁ z
  obtain ⟨_,_,p',y',f'⟩ := cubic_stretch_two q u g s' s₂
  obtain ⟨_,_,q',u',g'⟩ := cubic_rotate_two p' y' f' a' a₂ b' b₂ z'
  obtain ⟨_,_,p'',y'',f''⟩ := cubic_stretch_three q' u' g' s'' s₃
  exact cubic_rotate_three p'' y'' f'' a'' a₃ b'' b₃

#print axioms third_zero
end SP03.Series.Jet
end
