module
public import SP03.JetThirdActionCayley

/-! Effects of the three symmetric motions on the cubic data jet and
the constant coefficient of a simple pole. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet.Action
open Matrix FiniteCore
set_option maxHeartbeats 3000000
variable {X Y U P : H} {D V W Q R C E T A B : M}

def Shell (X : H) (W C : M) := low 1 (X-(mono (-1) W + datum C))

theorem Shell.lead (x : Shell X W C) : low 0 (X-mono (-1) W) := shell_lead x

theorem Shell.close (x : Shell X W C) (y : low 2 (Y-1)) : Shell (Y*X) W C := by
  have w := y.mul (pole_low x.lead)
  rw [show (2:ℚ)+ -1=1 by norm_num,Matrix.sub_mul,Matrix.one_mul] at w
  simpa only [Shell,sub_add_sub_cancel] using w.add x

theorem Shell.left (x : Shell X W C) (y : DiagPhase.Jet Y 1 A) :
    Shell (Y*X) W (C+A*W) := by
  have e : low 2 (Y-1-mono 1 A) := by
    rw [DiagPhase.Jet,DiagPhase.put_id, ← sub_sub] at y
    exact y
  have w := e.mul (pole_low x.lead)
  have u := (mono_low 1 A).right x.lead
  rw [show (2:ℚ)+ -1=1 by norm_num,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul] at w
  rw [Matrix.mul_sub,mono_prod,add_neg_cancel] at u
  rw [Shell, DiagPhase.put_plus]
  convert (w.add u).add x using 1
  change Y*X - (mono (-1) W + (datum C + mono 0 (A*W))) = _
  abel

theorem Shell.right (x : Shell X W C) (y : DiagPhase.Jet Y 1 B) :
    Shell (X*Y) W (C+W*B) := by
  have e : low 2 (Y-1-mono 1 B) := by
    rw [DiagPhase.Jet,DiagPhase.put_id, ← sub_sub] at y
    exact y
  have w := (pole_low x.lead).mul e
  have u := x.lead.left (mono_low 1 B)
  rw [show (-1:ℚ)+2=1 by norm_num,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one] at w
  rw [Matrix.sub_mul,mono_prod,neg_add_cancel] at u
  rw [Shell, DiagPhase.put_plus]
  convert (w.add u).add x using 1
  change X*Y - (mono (-1) W + (datum C + mono 0 (W*B))) = _
  abel

theorem cubic_stretch (k : critical U X)
    (x : low 2 (X-(mono (-1) W + datum C + mono 1 E))) (j : Third U D V Q R)
    (s : lie T) (s' : Tᵀ=T) (h : T*C=0) :
    ∃ U' X' : H, critical U' X' ∧ Shell X' W C ∧
      Third U' D (V+T*W) (Q-(1/2:ℂ) • (T*D)) (R+T*(E-(1/2:ℂ) • V)) := by
  obtain ⟨Y,P,e,f,l,_,r,y⟩ := symmetric_improved (r:=2) le_rfl s s'
  have a : Third P 1 0 (-(((2:ℂ)⁻¹) • T)) 0 := by
    rw [Third, DiagPhase.put_id, mono_null, add_zero, mono_null, add_zero, ← sub_sub,
      show mono 2 (-(((2:ℂ)⁻¹) • T)) = -tangent 2 T from
        Matrix.ext fun _ _ => HahnSeries.single_neg _ _, sub_neg_eq_add]
    exact r
  have m : Shell X W C := by
    have t := (x.mono (show (1:ℚ)≤2 by norm_num)).add (mono_low 1 E)
    rwa [← sub_sub, sub_add_cancel] at t
  have w := y.mul (pole_low m.lead)
  have t := (mono_low 2 T).mul x
  rw [show (5:ℚ)+ -1=4 by norm_num, Matrix.sub_mul] at w
  rw [show (2:ℚ)+2=4 by norm_num, Matrix.mul_sub,
    show datum C = mono 0 C from rfl, Matrix.mul_add, Matrix.mul_add, mono_prod, mono_prod, mono_prod,
    show (2:ℚ)+ -1=1 by norm_num, show (2:ℚ)+1=3 by norm_num, add_zero, h] at t
  have z := (a.mul j).shift (show low 4 ((Y-P)*X - (mono 1 (T*W) + mono 2 0 + mono 3 (T*E)))
    by simpa only [sub_add_sub_cancel] using w.add t)
  simp only [Matrix.one_mul,Matrix.zero_mul,zero_add,add_zero,Matrix.neg_mul,Matrix.smul_mul] at z
  refine ⟨_,_,critical_left k e f,m.close l,?_⟩
  rw [show Y*X+P*(U-X) = P*U+(Y-P)*X by rw [Matrix.mul_sub, Matrix.sub_mul]; abel]
  convert z using 1
  · rw [one_div]; abel
  rw [one_div, Matrix.mul_sub, Matrix.mul_smul]
  abel

theorem cubic_stretch_two (k : critical U X) (x : Shell X W C) (j : Third U D 0 Q R)
    (s : lie T) (s' : Tᵀ=T) :
    ∃ U' X' : H, critical U' X' ∧ low 0 (X'-mono (-1) W) ∧
      Third U' D 0 (Q+T*W) (R+T*(C-(1/2:ℂ) • D)) := by
  obtain ⟨Y,P,e,f,l,_,r,y⟩ := symmetric_improved (r:=3) (by norm_num) s s'
  have a : Third P 1 0 0 (-(((2:ℂ)⁻¹) • T)) := by
    rw [Third, DiagPhase.put_id, mono_null, add_zero, mono_null, add_zero, ← sub_sub,
      show mono 3 (-(((2:ℂ)⁻¹) • T)) = -tangent 3 T from
        Matrix.ext fun _ _ => HahnSeries.single_neg _ _, sub_neg_eq_add]
    exact r
  have w := y.mul (pole_low x.lead)
  have t := (mono_low 3 T).mul x
  rw [show (5:ℚ)+ -1=4 by norm_num, Matrix.sub_mul] at w
  rw [show (3:ℚ)+1=4 by norm_num, Matrix.mul_sub,
    show datum C = mono 0 C from rfl, Matrix.mul_add, mono_prod, mono_prod,
    show (3:ℚ)+ -1=2 by norm_num, add_zero] at t
  have z := (a.mul j).shift (show low 4 ((Y-P)*X - (mono 1 0 + mono 2 (T*W) + mono 3 (T*C)))
    by simpa only [sub_add_sub_cancel,mono_null,zero_add] using w.add t)
  simp only [Matrix.one_mul,Matrix.zero_mul,zero_add,add_zero,Matrix.neg_mul,Matrix.smul_mul] at z
  refine ⟨_,_,critical_left k e f,pole_left x.lead (l.mono (by norm_num)),?_⟩
  rw [show Y*X+P*(U-X) = P*U+(Y-P)*X by rw [Matrix.mul_sub, Matrix.sub_mul]; abel]
  convert z using 1
  rw [one_div, Matrix.mul_sub, Matrix.mul_smul]
  abel

theorem cubic_stretch_three (k : critical U X) (x : low 0 (X-mono (-1) W))
    (j : Third U D 0 0 R) (s : lie T) (s' : Tᵀ=T) :
    ∃ U' X' : H, critical U' X' ∧ low 0 (X'-mono (-1) W) ∧ Third U' D 0 0 (R+T*W) := by
  obtain ⟨Y,P,e,f,l,p,_,y⟩ := symmetric_improved (r:=4) (by norm_num) s s'
  have r := y.mul (pole_low x)
  have t := (mono_low 4 T).right x
  have u := p.right j.second.jet.now.1
  rw [show (5:ℚ)+ -1=4 by norm_num, Matrix.sub_mul] at r
  rw [Matrix.mul_sub,mono_prod,show (4:ℚ)+ -1=3 by norm_num] at t
  rw [Matrix.sub_mul, Matrix.one_mul] at u
  refine ⟨_,_,critical_left k e f,pole_left x (l.mono (by norm_num)),?_⟩
  rw [Third, mono_plus]
  convert (((r.add t).add u).add j) using 1
  simp only [Matrix.mul_sub, Matrix.sub_mul]
  abel

end SP03.Series.Jet.Action
end
