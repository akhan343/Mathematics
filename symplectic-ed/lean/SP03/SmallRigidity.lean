module
public import SP03.SmallJet

/-! A linear kernel criterion for uniqueness above a projective direction. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix
variable {m : ℕ} {U Z H G : ComplexMat m} {X Y : Mat m F} {k l : F}
  {c d e u v : ℂ} {q : ℚ} {i j : Idx m}

def Rigid (U Z : ComplexMat m) (i j : Idx m) :=
  ∀ H : ComplexMat m, ∀ c : ℂ, H i j=0 → Tangent U Z H c 0 → H=0 ∧ c=0

theorem Jet.sub (x : Jet U Z H c d) (y : Jet U Z G u v) :
    Jet U Z (H-G) (c-u) (d-v) := by
  refine ⟨?_,?_,?_⟩
  · rw [sharp_sub,Matrix.sub_mul,Matrix.mul_sub,sub_smul,← x.gram,← y.gram]; abel
  · have s : bracket Z (rot (H-G))=bracket Z (rot H)-bracket Z (rot G) := by
      simp only [rot_sub,bracket,sharp_sub,Matrix.mul_sub,Matrix.sub_mul]; abel
    rw [br_sub,s,sub_smul]
    have h := x.polar
    have g := y.polar
    rw [show ∀ A B C D E F : ComplexMat m, A-B+(C-D)+(E-F)=A+C+E-(B+D+F) by
      intros; abel,h,g,sub_zero]
  rw [br_sub,even,rot_sub,show ∀ A B : ComplexMat m, A-B+(rot A-rot B)=even A-even B by
    intros; unfold even; abel,x.linear,y.linear,sub_zero]

theorem Jet.scale (x : Jet U Z H c d) (a : ℂ) : Jet U Z (a • H) (a*c) (a*d) := by
  refine ⟨?_,?_,?_⟩
  · rw [sharp_smul,Matrix.smul_mul,Matrix.mul_smul,← smul_add,x.gram,smul_smul]
  · rw [br_scale,rot_smul,br_smul,← smul_smul,← smul_add,← smul_add,x.polar,smul_zero]
  rw [br_scale,even,rot_smul,← smul_add,← even,x.linear,smul_zero]

theorem Tangent.normalize (x : Tangent U Z H (e*c) e) (p : H i j=0) (n : e≠0) :
    ∃ W : ComplexMat m, W i j=0 ∧ Tangent U Z W c 1 := by
  have l := x.left.scale e⁻¹
  have r := x.right.scale e⁻¹
  rw [inv_mul_cancel_left₀ n,inv_mul_cancel₀ n] at l r
  exact ⟨e⁻¹ • H,by rw [Matrix.smul_apply,p,smul_zero],r,by rw [transpose_smul]; exact l⟩

theorem Rigid.unique (a : Rigid U Z i j) (x : Tangent U Z H c 1) (y : Tangent U Z G d 1)
    (h : H i j=0) (g : G i j=0) : c=d := by
  have s : Tangent U Z (H-G) (c-d) (1-1) :=
    ⟨x.right.sub y.right,by rw [transpose_sub]; exact x.left.sub y.left⟩
  rw [sub_self] at s
  exact sub_eq_zero.mp (a _ _ (by rw [Matrix.sub_apply,h,g,sub_zero]) s).2

theorem step_bound (a : Rigid U Z i j) (p : X i j = Y i j) (r : Branch U X k)
    (s : Branch U Y l) (x : initial 0 X Z) (y : initial 0 Y Z)
    (b : At 0 k c) (t : At 0 l d) (h : ∀ w<q, (square*(k-l)).coeff w=0) :
    low q (X-Y) := by
  by_cases eq : X-Y=0
  · rw [eq]; exact low_iff.mpr fun _ _ => part_zero _
  obtain ⟨w,m,n⟩ := leading eq
  exact m.mono (le_of_not_gt fun lt => by
    have v := tangent r s x y b t (show initial w (X-Y) (part w (X-Y)) from ⟨m,rfl⟩)
      (show At w (square*(k-l)) 0 from ⟨fun u f => h u (f.trans lt),h w lt⟩)
    rw [zero_mul] at v
    exact n (a _ _ (by simp [part,p]) v).1)

theorem step_jet (a : Rigid U Z i j) (p : X i j = Y i j) (r : Branch U X k)
    (s : Branch U Y l) (x : initial 0 X Z) (y : initial 0 Y Z)
    (b : At 0 k c) (t : At 0 l d) (ne : k≠l) :
    ∃ H : ComplexMat m, H i j=0 ∧ Tangent U Z H (c+d) 1 := by
  obtain ⟨q,e,f,g⟩ := At.find (mul_ne_zero (show square≠0 from mul_ne_zero nonzero nonzero)
    (sub_ne_zero.mpr ne))
  have w := step_bound a p r s x y b t f.lo
  have v := tangent r s x y b t (show initial q (X-Y) (part q (X-Y)) from ⟨w,rfl⟩) f
  exact v.normalize (by simp [part,p]) g

end SP03.Series.Small
end
