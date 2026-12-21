module
public import SP03.BallSecant

/-! The numerical inequalities imply the ball and contraction conditions. -/
@[expose] public section
noncomputable section
namespace SP03.Ball
open Matrix Metric PrimeLift
variable {m : ℕ} {U X Y H : ComplexMat m} {x y : Coords m} {r a b : ℝ}
variable {B : Pre m} {η : ℝ}

theorem secant_bound (h : valid U x r B η a b) (y z : Coords m)
    {t u : ℝ} (s : dist y x+dist z x≤t) (k : dist y z≤u) :
    2*dist (newton B U y) (newton B U z) ≤ (2*a+8*m*b*t)*u := by
  have na := h.2.1
  have nb := h.2.2.1
  have p : 0 ≤ t := le_trans (by positivity) s
  exact (secant h y z).trans (mul_le_mul (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left s (by positivity))) k dist_nonneg (by positivity))

theorem contraction (h : valid U x r B η a b)
    (y : Coords m) (v : y ∈ closedBall x r) (z : Coords m) (w : z ∈ closedBall x r) :
    dist (newton B U y) (newton B U z) ≤
      (a+8*m*b*r)*dist y z := by
  have j := secant_bound h y z (add_le_add (mem_closedBall.mp v) (mem_closedBall.mp w))
    le_rfl
  linarith only [j]

theorem maps (h : valid U x r B η a b) (y : Coords m) (v : y ∈ closedBall x r) :
    dist (newton B U y) x ≤ η+a*r+8*m*b*r^2/2 := by
  have k := mem_closedBall.mp v
  have j := secant_bound h y x (t:=r) (by rwa [dist_self,add_zero]) k
  have e : dist (newton B U x) x≤η := by
    rw [dist_eq_norm_sub,newton,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact h.2.2.2.2.1
  linarith only [dist_triangle (newton B U y) (newton B U x) x,j,e]

theorem regular (h : valid U x r B η a b) (v : y ∈ closedBall x r) :
    Function.Injective (linOp U (matrixOf y)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro H z
  have t : PrimeLift.slope U (matrixOf y) H=0 := z
  have e := differential h (matrixOf y) H
  rw [t,map_zero,sub_zero,flat_matrix] at e
  have p : a+8*m*b*dist y x<1 :=
    lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mem_closedBall.mp v)
      (by have := h.2.2.1; positivity))) h.2.2.2.2.2.2.2
  by_contra n
  have g : flat H≠0 := fun u => n (congrArg matrixOf u)
  exact e.not_gt (by simpa only [one_mul] using
    mul_lt_mul_of_pos_right p (norm_pos_iff.mpr g))


theorem pre_inj (h : valid U x r B η a b) : Function.Injective B := by
  have k := regular h (mem_closedBall_self h.1)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro Y e
  obtain ⟨H,rfl⟩ := LinearMap.surjective_of_injective k Y
  have z := h.2.2.2.2.2.1 H
  change B (PrimeLift.slope U (matrixOf x) H)=0 at e
  rw [e,sub_zero] at z
  have ar : a<1 := lt_of_le_of_lt (le_add_of_nonneg_right
    (by have := h.2.2.1; have := h.1; positivity : 0≤8*m*b*r)) h.2.2.2.2.2.2.2
  by_cases p : flat H=0
  · have q : H=0 := congrArg matrixOf p
    rw [q,map_zero]
  exact False.elim (z.not_gt (by simpa only [one_mul] using
                 mul_lt_mul_of_pos_right ar (norm_pos_iff.mpr p)))

theorem unique (h : valid U x r B η a b) :
    ∃! y, y ∈ closedBall x r ∧ critical U (matrixOf y) := by
  have p := h.1
  have t := h.2.1
  have n := h.2.2.1
  apply isolation (newton B U) (fun z => critical U (matrixOf z)) x r η a (8*m*b)
    p (by positivity) h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2 (maps h) (contraction h)
  intro y _
  rw [newton,sub_eq_self,← map_zero B,(pre_inj h).eq_iff]
  have e := full_zero (flat U) y
  rw [matrix_flat] at e
  rw [← e]
  constructor
  · exact fun k => congrArg flat k
  · exact fun k => congrArg matrixOf k

end SP03.Ball
end
