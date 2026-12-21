module
public import SP03.JetThirdAction

/-! Quartic jets over the Hahn field, with an explicit fifth-order
remainder. The coefficient convention uses ordinary powers of the parameter. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet.Action
open Matrix FiniteCore
set_option maxHeartbeats 3200000
variable {X Y B Z : H} {D E V W Q R A T S I J : M}

def Fourth (X : H) (D V Q T I : M) :=
  low 5 (X - (datum D + mono 1 V + mono 2 Q + mono 3 T + mono 4 I))

theorem Fourth.third (h : Fourth X D V Q T I) : Third X D V Q T := by
  have e := (low.mono h (show (4:ℚ) ≤ 5 by norm_num)).add (mono_low 4 I)
  rwa [← sub_sub, sub_add_cancel] at e

theorem Fourth.mul (h : Fourth X D V Q T I) (k : Fourth Y E W R S J) :
    Fourth (X*Y) (D*E) (V*E+D*W) (Q*E+V*W+D*R) (T*E+Q*W+V*R+D*S)
      (I*E+T*W+Q*R+V*S+D*J) := by
  have t := (mono_low 4 I).mul k.third.second.jet.first
  have u := (mono_low 3 T).mul k.third.second.jet
  have w := (mono_low 2 Q).mul k.third.second
  have r := (mono_low 1 V).mul k.third
  rw [show (4:ℚ)+1=5 by norm_num] at t
  rw [show (3:ℚ)+2=5 by norm_num] at u
  rw [show (2:ℚ)+3=5 by norm_num] at w
  rw [show (1:ℚ)+4=5 by norm_num] at r
  have z := (((((low.right h k.third.second.jet.now.1).add t).add u).add w).add r).add
    (low.left (datum_low D) k)
  rw [Fourth]
  convert z using 1
  have l (D : M) : datum D = mono 0 D := rfl
  simp only [l, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add,
    mono_prod, add_zero, zero_add, one_add_one_eq_two, show (1:ℚ)+2=3 by norm_num,
    show (2:ℚ)+1=3 by norm_num,show (1:ℚ)+3=4 by norm_num,show (3:ℚ)+1=4 by norm_num,
    show (2:ℚ)+2=4 by norm_num,mono_plus]
  abel

theorem Fourth.add (h : Fourth X D V Q T I) (k : Fourth Y E W R S J) :
    Fourth (X+Y) (D+E) (V+W) (Q+R) (T+S) (I+J) := by
  rw [Fourth,DiagPhase.put_plus, mono_plus, mono_plus, mono_plus, mono_plus]
  convert low.add h k using 1
  abel

theorem Fourth.sub (h : Fourth X D V Q T I) (k : Fourth Y E W R S J) :
    Fourth (X-Y) (D-E) (V-W) (Q-R) (T-S) (I-J) := by
  rw [Fourth,DiagPhase.put_minus, mono_minus, mono_minus, mono_minus, mono_minus]
  convert low.sub h k using 1
  abel

theorem Fourth.shift (h : Fourth X D V Q T I)
    (z : low 5 (Y - (mono 2 R + mono 3 S + mono 4 J))) :
    Fourth (X+Y) D V (Q+R) (T+S) (I+J) := by
  rw [Fourth, mono_plus, mono_plus, mono_plus]
  convert low.add h z using 1
  abel

theorem Fourth.identity : Fourth 1 1 0 0 0 0 := by
  simp only [Fourth,DiagPhase.put_id,mono_null,add_zero,sub_self]
  exact low_zero _

theorem Fourth.same (h : Fourth X D V Q T I) (k : Fourth Y D V Q T I) : low 5 (X-Y) := by
  simpa only [sub_sub_sub_cancel_right] using low.sub h k

theorem Fourth.zeros (k : Fourth X 0 0 0 0 0) : low 5 X := by
  have z : datum (0:M) = 0 := mono_null 0
  simpa only [Fourth,z,mono_null,add_zero,sub_zero] using k

theorem Fourth.final (h : Fourth X D 0 0 0 I) : low 5 (X - (datum D + mono 4 I)) := by
  simpa only [Fourth,mono_null,add_zero] using h

end SP03.Series.Jet.Action
end
