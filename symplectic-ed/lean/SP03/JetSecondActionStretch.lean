module
public import SP03.JetSecondActionCayley

/-! Stretching the Laurent solution at order two or three. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet.Action
open Matrix FiniteCore
set_option maxHeartbeats 2000000
variable {P Y X U : H} {D V W Q C T : M}

theorem half_lie (h : lie T) : lie (((2:ℂ)⁻¹) • T) := by
  rw [lie, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
    show Tᵀ * std 4 ℂ + std 4 ℂ * T = 0 from h, smul_zero]

theorem symmetric_pair {r : ℚ} (l : 2 ≤ r) (h : lie T) (s : Tᵀ=T) :
    ∃ Y P : H, Sp Y ∧ Pᵀ*Y=1 ∧ low 1 (Y-1) ∧ low r (P-1) ∧
      low 4 (P-1+tangent r T) ∧ low 4 (Y-P-mono r T) := by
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
  rw [← neg_add, show B+B = tangent r T from tangent_twice r A, sub_neg_eq_add] at m
  rw [show B+B = tangent r T from tangent_twice r A] at u
  refine ⟨move B Z,move (-B) R,DiagPhase.cayley_sp (tangent_lie r (half_lie h)) i,
    duality d i j, y.mono g, p, m.mono t, ?_⟩
  rw [← tangent_twice]
  convert (u.sub m).mono t using 1
  abel

theorem shell_lead (x : low 1 (X-(mono (-1) W + datum C))) :
    low 0 (X - mono (-1) W) := by
  rw [← sub_sub] at x
  simpa only [sub_add_cancel] using (x.mono zero_le_one).add (datum_low C)

theorem symmetric_product (x : low 1 (X-(mono (-1) W + datum C)))
    (y : low 4 (Y-P-mono 2 T)) :
    low 3 ((Y-P)*X - (mono 1 (T*W) + mono 2 (T*C))) := by
  have r := y.mul (pole_low (shell_lead x))
  have t := (mono_low 2 T).mul x
  rw [show (4:ℚ)+ -1=3 by norm_num, Matrix.sub_mul] at r
  rw [show (2:ℚ)+1=3 by norm_num, Matrix.mul_sub,
    show datum C = mono 0 C from rfl, Matrix.mul_add, mono_prod, mono_prod,
    show (2:ℚ)+ -1=1 by norm_num, add_zero] at t
  simpa only [sub_add_sub_cancel] using r.add t

theorem symmetric_second (h : critical U X) (x : low 1 (X-(mono (-1) W + datum C)))
    (j : Second U D V Q) (s : lie T) (s' : Tᵀ=T) :
    ∃ U' X' : H, critical U' X' ∧ low 0 (X'-mono (-1) W) ∧
      Second U' D (V+T*W) (Q+T*C-(1/2:ℂ) • (T*D)) := by
  obtain ⟨Y,P,e,f,l,_,r,y⟩ := symmetric_pair (r:=2) le_rfl s s'
  have a : Second P 1 0 (-(((2:ℂ)⁻¹) • T)) := by
    rw [Second, DiagPhase.put_id, mono_null, add_zero, ← sub_sub,
      show mono 2 (-(((2:ℂ)⁻¹) • T)) = -tangent 2 T from
        Matrix.ext fun _ _ => HahnSeries.single_neg _ _, sub_neg_eq_add]
    exact r.mono (by norm_num)
  have z := (a.mul j).shift (symmetric_product x y)
  simp only [Matrix.one_mul, Matrix.zero_mul, zero_add, Matrix.neg_mul, Matrix.smul_mul] at z
  refine ⟨_,_,critical_left h e f,pole_left (shell_lead x) l,?_⟩
  rw [show Y*X+P*(U-X) = P*U+(Y-P)*X by rw [Matrix.mul_sub, Matrix.sub_mul]; abel]
  convert z using 1
  rw [one_div]
  abel

theorem symmetric_late (h : critical U X) (x : low 0 (X-mono (-1) W))
    (j : Second U D V Q) (s : lie T) (s' : Tᵀ=T) :
    ∃ U' X' : H, critical U' X' ∧ low 0 (X'-mono (-1) W) ∧
      Second U' D V (Q+T*W) := by
  obtain ⟨Y,P,e,f,l,p,_,y⟩ := symmetric_pair (r:=3) (by norm_num) s s'
  have r := y.mul (pole_low x)
  have t := (mono_low 3 T).right x
  have u := p.right j.jet.now.1
  rw [show (4:ℚ)+ -1=3 by norm_num, Matrix.sub_mul] at r
  rw [Matrix.mul_sub, mono_prod, show (3:ℚ)+ -1=2 by norm_num] at t
  rw [Matrix.sub_mul, Matrix.one_mul] at u
  refine ⟨_,_,critical_left h e f,pole_left x l,?_⟩
  rw [Second, mono_plus]
  convert (((r.add t).add u).add j) using 1
  simp only [Matrix.mul_sub,Matrix.sub_mul]
  abel

end SP03.Series.Jet.Action
end
