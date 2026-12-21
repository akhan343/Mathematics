module
public import SP03.JetSecondAction

/-! Cubic products and Cayley motions at three successive orders. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet.Action
open Matrix FiniteCore
set_option maxHeartbeats 2600000
variable {X Y B Z : H} {D E V W Q R A T S : M}

def Third (X : H) (D V Q T : M) :=
  low 4 (X - (datum D + mono 1 V + mono 2 Q + mono 3 T))

theorem Third.second (h : Third X D V Q T) : Second X D V Q := by
  have e := (low.mono h (show (3:ℚ) ≤ 4 by norm_num)).add (mono_low 3 T)
  rwa [← sub_sub,sub_add_cancel] at e

theorem Third.mul (h : Third X D V Q T) (k : Third Y E W R S) :
    Third (X*Y) (D*E) (V*E+D*W) (Q*E+V*W+D*R) (T*E+Q*W+V*R+D*S) := by
  have t := (mono_low 3 T).mul k.second.jet.first
  have u := (mono_low 2 Q).mul k.second.jet
  have w := (mono_low 1 V).mul k.second
  rw [show (3:ℚ)+1=4 by norm_num] at t
  rw [show (2:ℚ)+2=4 by norm_num] at u
  rw [show (1:ℚ)+3=4 by norm_num] at w
  have z := ((((low.right h k.second.jet.now.1).add t).add u).add w).add (low.left (datum_low D) k)
  rw [Third]
  convert z using 1
  have r (D : M) : datum D = mono 0 D := rfl
  simp only [r, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add,
    mono_prod, add_zero, zero_add, one_add_one_eq_two, show (1:ℚ)+2=3 by norm_num,
    show (2:ℚ)+1=3 by norm_num, mono_plus]
  abel

theorem Third.shift (h : Third X D V Q T)
    (z : low 4 (Y - (mono 1 W + mono 2 R + mono 3 S))) :
    Third (X+Y) D (V+W) (Q+R) (T+S) := by
  rw [Third, mono_plus, mono_plus, mono_plus]
  convert low.add h z using 1
  abel

theorem move_equation (t : (1-B)*Z=1) : move B Z - 1 - (B+B) = B*(move B Z-1) := by
  have l : move B Z - B * move B Z = 1 + B := by
    have c : (1-B)*(1+B) = (1+B)*(1-B) := by
      simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
      abel
    conv_lhs => lhs; rw [← Matrix.one_mul (move B Z)]
    rw [← Matrix.sub_mul, move, ← Matrix.mul_assoc, c, Matrix.mul_assoc, t, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.mul_one]
  conv_lhs => rw [show move B Z = 1+B + B*move B Z from eq_add_of_sub_eq l]
  abel

theorem third_estimate (b : low 1 B) (t : (1-B)*Z=1) (v : low 0 Z) :
    low 4 (move B Z - 1 - (B+B) - B*(B+B) - B*(B*(B+B))) := by
  have z := b.mul (second_estimate b t v)
  rw [show (1:ℚ)+3=4 by norm_num] at z
  rw [move_equation t, ← Matrix.mul_sub, ← Matrix.mul_sub]
  exact z

theorem orthogonal_third (h : lie A) (s : skew A) :
    ∃ P : H, Sp P ∧ Pᵀ * P = 1 ∧
      Third P 1 A ((1/2:ℂ) • (A*A)) ((1/4:ℂ) • (A*A*A)) := by
  obtain ⟨Z,i,v⟩ := DiagPhase.small_inverse (mono_low 1 (((2:ℂ)⁻¹) • A))
  refine ⟨_,DiagPhase.cayley_sp (tangent_lie 1 h) i,duality (tangent_skew 1 s) i i,?_⟩
  have e := third_estimate (B:=tangent 1 A) (mono_low _ _) i v
  rw [tangent_twice,tangent,mono_prod,Matrix.smul_mul,one_add_one_eq_two,
    mono_prod, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc,
    show (1:ℚ)+2=3 by norm_num,show (2:ℂ)⁻¹*2⁻¹=1/4 by norm_num] at e
  rw [Third,DiagPhase.put_id,← sub_sub,← sub_sub,← sub_sub,one_div]
  exact e

theorem orthogonal_two (h : lie A) (s : skew A) :
    ∃ P : H, Sp P ∧ Pᵀ*P = 1 ∧ Third P 1 0 A 0 := by
  have b : low 2 (tangent 2 A) := mono_low _ _
  obtain ⟨Z,i,v⟩ := DiagPhase.small_inverse (b.mono (show (1:ℚ) ≤ 2 by norm_num))
  refine ⟨_,DiagPhase.cayley_sp (tangent_lie 2 h) i,duality (tangent_skew 2 s) i i,?_⟩
  have e := (estimate b i v).2
  rw [tangent_twice, show (2:ℚ)+2=4 by norm_num] at e
  rw [Third,DiagPhase.put_id,mono_null,add_zero,mono_null,add_zero,← sub_sub]
  exact e

theorem orthogonal_three (h : lie A) (s : skew A) :
    ∃ P : H, Sp P ∧ Pᵀ*P = 1 ∧ Third P 1 0 0 A := by
  have b : low 3 (tangent 3 A) := mono_low _ _
  obtain ⟨Z,i,v⟩ := DiagPhase.small_inverse (b.mono (show (1:ℚ) ≤ 3 by norm_num))
  refine ⟨_,DiagPhase.cayley_sp (tangent_lie 3 h) i,duality (tangent_skew 3 s) i i,?_⟩
  have e := (estimate b i v).2.mono (show (4:ℚ) ≤ 3+3 by norm_num)
  rw [tangent_twice] at e
  rw [Third,DiagPhase.put_id,mono_null,add_zero,mono_null,add_zero,← sub_sub]
  exact e

theorem symmetric_improved {r : ℚ} (l : 2 ≤ r) (h : lie T) (s : Tᵀ=T) :
    ∃ Y P : H, Sp Y ∧ Pᵀ*Y=1 ∧ low r (Y-1) ∧ low r (P-1) ∧
      low 4 (P-1+tangent r T) ∧ low 5 (Y-P-mono r T) := by
  let A := ((2:ℂ)⁻¹) • T
  let B := tangent r A
  have b : low r B := mono_low _ _
  have c : low r (-B) := by simpa using (low_zero r).sub b
  have g : 1 ≤ r := by linarith
  have t : 4 ≤ r+r := by linarith
  obtain ⟨Z,i,v⟩ := DiagPhase.small_inverse (b.mono g)
  obtain ⟨R,j,w⟩ := DiagPhase.small_inverse (c.mono g)
  obtain ⟨y,u⟩ := estimate b i v
  obtain ⟨p,m⟩ := estimate c j w
  have d : (-B)ᵀ= -B := by
    rw [transpose_neg, show Bᵀ=B from tangent_sym r (show Aᵀ=A by unfold A; rw [transpose_smul,s])]
  have w₁ := b.mul u
  have w₂ := c.mul m
  rw [Matrix.mul_sub, ← move_equation i] at w₁
  rw [Matrix.mul_sub, ← move_equation j, ← neg_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg] at w₂
  rw [← neg_add, show B+B = tangent r T from tangent_twice r A, sub_neg_eq_add] at m
  refine ⟨move B Z,move (-B) R,DiagPhase.cayley_sp (tangent_lie r (half_lie h)) i,
    duality d i j, y, p, m.mono t, ?_⟩
  rw [← tangent_twice, show tangent r T = B+B from (tangent_twice r A).symm]
  convert (w₁.sub w₂).mono (show 5 ≤ r+(r+r) by linarith) using 1
  abel

end SP03.Series.Jet.Action
end
