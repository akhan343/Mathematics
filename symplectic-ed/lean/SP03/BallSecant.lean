module
public import SP03.BallProducts

/-! A secant estimate without a mean-value or interval arithmetic oracle. -/
@[expose] public section
noncomputable section
namespace SP03.Ball
open Matrix Metric PrimeLift
variable {m : ℕ} {U X Y H : ComplexMat m} {x y : Coords m} {r a b : ℝ}
variable {B : Pre m} {η : ℝ}

def valid (U : ComplexMat m) (x : Coords m) (r : ℝ) (B : Pre m) (η a b : ℝ) :=
  0≤r ∧ 0≤a ∧ 0≤b ∧ Bound B b ∧
    ‖B (eqs U (matrixOf x))‖ ≤ η ∧
    (∀ H, ‖flat H-B (PrimeLift.slope U (matrixOf x) H)‖ ≤ a*‖flat H‖) ∧
    η+a*r+8*m*b*r^2/2<r ∧ a+8*m*b*r<1

def newton (B : Pre m) (U : ComplexMat m) (x : Coords m) :=
  x-B (eqs U (matrixOf x))

theorem differential (h : valid U x r B η a b) (Y H : ComplexMat m) :
    ‖flat H-B (PrimeLift.slope U Y H)‖ ≤
      (a+8*m*b*dist (flat Y) x)*‖flat H‖ := by
  have t := slope_bound h.2.2.2.1 U (matrixOf x) Y H
  rw [map_sub] at t
  rw [dist_eq_norm_sub,show flat Y-x=flat (Y-matrixOf x) by rfl,add_mul]
  refine le_trans ?_ (add_le_add (h.2.2.2.2.2.1 H) t)
  simpa only [sub_sub_sub_cancel_right] using
    norm_sub_le (flat H-B (PrimeLift.slope U (matrixOf x) H))
      (B (PrimeLift.slope U Y H)-B (PrimeLift.slope U (matrixOf x) H))

theorem polarization (U Y Z : ComplexMat m) :
    eqs U Y - eqs U Z + (eqs U Y - eqs U Z)=
      PrimeLift.slope U Y (Y-Z) + PrimeLift.slope U Z (Y-Z) := by
  simp only [eqs,PrimeLift.slope,transpose_sub,Matrix.mul_sub,Matrix.sub_mul]
  abel

theorem doubled (u : Coords m) : ‖u+u‖=2*‖u‖ := by
  rw [← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]

theorem secant (h : valid U x r B η a b) (y z : Coords m) :
    2*dist (newton B U y) (newton B U z) ≤
      (2*a+8*m*b*(dist y x+dist z x))*dist y z := by
  let Y := matrixOf y
  let Z := matrixOf z
  let H := Y-Z
  have e := congrArg B (polarization U Y Z)
  simp only [map_add,map_sub] at e
  have s : newton B U y-newton B U z=flat H-(B (eqs U Y)-B (eqs U Z)) := by
    rw [show flat H=y-z from rfl]
    dsimp [newton,Y,Z]
    abel
  rw [dist_eq_norm_sub (newton B U y),s,← doubled,sub_add_sub_comm,e,← sub_add_sub_comm]
  refine (norm_add_le _ _).trans ((add_le_add (differential h Y H) (differential h Z H)).trans ?_)
  rw [show flat H=y-z from rfl,flat_matrix,flat_matrix,dist_eq_norm_sub y z]
  exact le_of_eq (by ring)

end SP03.Ball
end
