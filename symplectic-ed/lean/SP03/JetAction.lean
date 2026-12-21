module
public import SP03.JetActionCayley

/-! Orthogonal symplectic motions change the first velocity by AD+DB.
A symmetric Lie generator acting at order two contributes twice its
product with the simple-pole coefficient. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix FiniteCore Action
set_option maxHeartbeats 2000000
variable {P Q X Y U : H} {A B D S V W : M}

namespace Action

theorem compose (p : Sp P) (q : Sp Q) : Sp (P*Q) := by
  have k := congrArg (fun T : H => Qᵀ*T*Q) (show Pᵀ*std 4 F*P=std 4 F from p)
  rw [show Qᵀ*std 4 F*Q=std 4 F from q] at k
  simpa only [Sp,transpose_mul,Matrix.mul_assoc] using k

theorem critical_left (h : critical U X) (q : Sp Q) (z : Pᵀ*Q=1) :
    critical (Q*X+P*(U-X)) (Q*X) := by
  refine polynomial_system.mpr ⟨compose q h.1,?_⟩
  have e : residual (Q*X + P*(U-X)) (Q*X) = residual U X := by
    rw [residual,residual,add_sub_cancel_left,transpose_mul,
      Matrix.mul_assoc _ Pᵀ (Q*X),← Matrix.mul_assoc Pᵀ Q,z,Matrix.one_mul]
  rw [e]
  exact (polynomial_system.mp h).2

theorem critical_orthogonal (h : critical U X) (q : Sp Q) (z : Qᵀ*Q=1) :
    critical (Q*U) (Q*X) := by
  simpa only [Matrix.mul_sub,add_sub_cancel] using critical_left h q z

theorem critical_right (h : critical U X) (q : Sp Q) (z : Qᵀ*Q=1) :
    critical (U*Q) (X*Q) := by
  have t : Q*std 4 F=std 4 F*Q := by
    have u := congrArg (fun C => Q*C) (show Qᵀ*std 4 F*Q=std 4 F from q)
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,mul_eq_one_comm.mp z,Matrix.one_mul] at u
    exact u.symm
  have e : residual (U*Q) (X*Q) = Qᵀ * residual U X * Q := by
    rw [residual,residual,← Matrix.sub_mul,transpose_mul]
    simp only [Matrix.mul_assoc,t]
  refine polynomial_system.mpr ⟨compose h.1 q,?_⟩
  rw [e,skew,transpose_mul,transpose_mul,transpose_transpose,
    show (residual U X)ᵀ = -residual U X from (polynomial_system.mp h).2,
    Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]

theorem pole_low (x : low 0 (X-mono (-1) W)) : low (-1) X := by
  simpa only [sub_add_cancel] using
    (x.mono (show (-1:ℚ) ≤ 0 by norm_num)).add (mono_low (-1) W)

theorem pole_part (x : low 0 (X-mono (-1) W)) : part (-1) X = W := by
  have h := low_iff.mp x (-1) (by norm_num)
  rwa [part_sub,part_mono,sub_eq_zero] at h

theorem pole_left (x : low 0 (X-mono (-1) W)) (p : low 1 (P-1)) :
    low 0 (P*X-mono (-1) W) := by
  have k := p.mul (pole_low x)
  rw [Matrix.sub_mul,Matrix.one_mul,add_neg_cancel] at k
  simpa only [sub_add_sub_cancel] using k.add x

theorem pole_right (x : low 0 (X-mono (-1) W)) (p : low 1 (P-1)) :
    low 0 (X*P-mono (-1) W) := by
  have k := (pole_low x).mul p
  rw [Matrix.mul_sub,Matrix.mul_one,neg_add_cancel] at k
  simpa only [sub_add_sub_cancel] using k.add x

theorem rotate (h : critical U X) (x : low 0 (X-mono (-1) W))
    (j : DiagPhase.Jet U D V) (a : lie A) (a' : skew A) (b : lie B) (b' : skew B) :
    ∃ U' X', critical U' X' ∧ low 0 (X'-mono (-1) W) ∧
      DiagPhase.Jet U' D (V+(A*D+D*B)) := by
  obtain ⟨P,p,f,r⟩ := orthogonal a a'
  obtain ⟨Q,q,g,t⟩ := orthogonal b b'
  have l := r.first
  have u := t.first
  rw [DiagPhase.put_id] at l u
  refine ⟨_,_,critical_right (critical_orthogonal h p f) q g,pole_right (pole_left x l) u,?_⟩
  have e := (r.mul j).mul t
  simp only [Matrix.one_mul,Matrix.mul_one] at e
  rwa [add_comm (A*D),add_assoc] at e

theorem symmetric_velocity (x : low 0 (X-mono (-1) W)) (j : DiagPhase.Jet U D V)
    (p : low 2 (P-1)) (u : low 4 (Q-1-mono 2 S)) (r : low 4 (P-1+mono 2 S)) :
    DiagPhase.Jet (Q*X + P*(U-X)) D (V+(2:ℂ) • (S*W)) := by
  have y := pole_low x
  have s := u.mul y
  have t := r.mul y
  have b := (mono_low 2 S).mul x
  have e := p.right j.now.1
  rw [show (4:ℚ) + -1 = 3 by norm_num] at s t
  rw [add_zero] at b
  rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul] at s
  rw [Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul] at t
  rw [Matrix.mul_sub,mono_prod,show (2:ℚ) + -1=1 by norm_num] at b
  rw [Matrix.sub_mul,Matrix.one_mul] at e
  have z := ((s.sub t).mono (show (2:ℚ) ≤ 3 by norm_num)).add
    ((b.add b).add (e.add (show low 2 (U-(datum D+mono 1 V)) from j)))
  rw [DiagPhase.Jet,two_smul ℂ,mono_plus,mono_plus,Matrix.mul_sub]
  convert z using 1
  abel

theorem stretch (h : critical U X) (x : low 0 (X-mono (-1) W))
    (j : DiagPhase.Jet U D V) (s : lie S) (s' : Sᵀ=S) :
    ∃ U' X', critical U' X' ∧ low 0 (X'-mono (-1) W) ∧
      DiagPhase.Jet U' D (V+(2:ℂ) • (S*W)) := by
  obtain ⟨Q,P,q,z,l,m,u,r⟩ := symmetric s s'
  exact ⟨_,_,critical_left h q z,pole_left x (l.mono (by norm_num)),symmetric_velocity x j m u r⟩

end Action

theorem action (k : critical U X) (x : low 0 (X-mono (-1) W))
    (j : DiagPhase.Jet U D V) (a : lie A) (a' : skew A) (b : lie B) (b' : skew B)
    (s : lie S) (s' : Sᵀ=S) :
    ∃ U' X', critical U' X' ∧ low (-1) X' ∧ part (-1) X' = W ∧
      DiagPhase.Jet U' D (V+(A*D+D*B)+(2:ℂ) • (S*W)) := by
  obtain ⟨_,_,h,y,t⟩ := rotate k x j a a' b b'
  obtain ⟨_,_,c,p,v⟩ := stretch h y t s s'
  exact ⟨_,_,c,pole_low p,pole_part p,v⟩

#print axioms action
end SP03.Series.Jet

