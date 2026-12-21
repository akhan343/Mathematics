module
public import SP03.JetAction

/-! Second-order products and Cayley lifts over the Hahn field. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet.Action
open Matrix FiniteCore
set_option maxHeartbeats 2000000

variable {X Y B Z : H} {D E V W Q R A : M}

def Second (X : H) (D V Q : M) := low 3 (X - (datum D + mono 1 V + mono 2 Q))

theorem Second.jet (h : Second X D V Q) : DiagPhase.Jet X D V := by
  have e := (low.mono h (show (2:ℚ) ≤ 3 by norm_num)).add (mono_low 2 Q)
  rwa [← sub_sub,sub_add_cancel] at e

theorem Second.mul (h : Second X D V Q) (k : Second Y E W R) :
    Second (X*Y) (D*E) (V*E+D*W) (Q*E+V*W+D*R) := by
  have t := (mono_low 2 Q).mul k.jet.first
  have u := (mono_low 1 V).mul k.jet
  rw [show (2:ℚ)+1=3 by norm_num] at t
  rw [show (1:ℚ)+2=3 by norm_num] at u
  have z := (((low.right h k.jet.now.1).add t).add u).add (low.left (datum_low D) k)
  rw [Second]
  convert z using 1
  have r (D : M) : datum D = mono 0 D := rfl
  simp only [r, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add,
    mono_prod, add_zero, zero_add, one_add_one_eq_two, mono_plus]
  abel

theorem Second.shift (h : Second X D V Q)
    (z : low 3 (Y - (mono 1 W + mono 2 R))) : Second (X+Y) D (V+W) (Q+R) := by
  rw [Second, mono_plus, mono_plus]
  convert low.add h z using 1
  abel

theorem Second.first_id (h : Second X 1 V Q) : low 1 (X - 1) := by
  simpa only [DiagPhase.put_id] using h.jet.first

theorem second_estimate (b : low 1 B) (t : (1-B)*Z=1) (v : low 0 Z) :
    low 3 (move B Z - 1 - (B+B) - B*(B+B)) := by
  have u := b.mul (estimate b t v).2
  rw [show (1:ℚ)+(1+1)=3 by norm_num] at u
  have r : move B Z - 1 - (B+B) = B*(move B Z-1) := by
    have l : move B Z - B * move B Z = 1 + B := by
      have c : (1-B)*(1+B) = (1+B)*(1-B) := by
        simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
        abel
      conv_lhs => lhs; rw [← Matrix.one_mul (move B Z)]
      rw [← Matrix.sub_mul, move,
        ← Matrix.mul_assoc, c, Matrix.mul_assoc, t, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.mul_one]
    conv_lhs => rw [show move B Z = 1+B + B*move B Z from eq_add_of_sub_eq l]
    abel
  rw [r, ← Matrix.mul_sub]
  exact u

theorem orthogonal_second (h : lie A) (s : skew A) :
    ∃ P : H, Sp P ∧ Pᵀ * P = 1 ∧ Second P 1 A (((2:ℂ)⁻¹) • (A*A)) := by
  obtain ⟨Z,i,v⟩ := DiagPhase.small_inverse (mono_low 1 (((2:ℂ)⁻¹) • A))
  refine ⟨_,DiagPhase.cayley_sp (tangent_lie 1 h) i,duality (tangent_skew 1 s) i i,?_⟩
  have e := second_estimate (B:=tangent 1 A) (mono_low _ _) i v
  rw [tangent_twice,tangent,mono_prod,Matrix.smul_mul,one_add_one_eq_two] at e
  rw [Second,DiagPhase.put_id,← sub_sub,← sub_sub]
  exact e

theorem orthogonal_late (h : lie A) (s : skew A) :
    ∃ P : H, Sp P ∧ Pᵀ*P = 1 ∧ Second P 1 0 A := by
  have b : low 2 (tangent 2 A) := mono_low _ _
  obtain ⟨Z,i,v⟩ := DiagPhase.small_inverse (b.mono (show (1:ℚ) ≤ 2 by norm_num))
  refine ⟨_,DiagPhase.cayley_sp (tangent_lie 2 h) i,duality (tangent_skew 2 s) i i,?_⟩
  have e := (estimate b i v).2.mono (show (3:ℚ) ≤ 2+2 by norm_num)
  rw [tangent_twice] at e
  rw [Second,DiagPhase.put_id,mono_null,add_zero,← sub_sub]
  exact e

end SP03.Series.Jet.Action
end
