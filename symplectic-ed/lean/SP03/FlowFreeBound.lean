module
public import SP03.BallRows

/-! Explicit contraction estimates from a right inverse at an approximate point.
A small right residual makes the composite an isomorphism. Correcting the
approximate right inverse gives an exact inverse in the Newton argument. -/
@[expose] public section
noncomputable section
namespace SP03.FlowFreeBound
open Matrix PrimeLift Ball Metric
abbrev M := ComplexMat 4
abbrev Col := Entry 4 → M

def columns (Y : Col) : Module.End ℂ M where
  toFun A := ∑ l, flat A l • Y l
  map_add' A B := by simp only [flat_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c A := by simp only [flat_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    mul_smul,Finset.smul_sum]

theorem columns_bound {Y : Col} {b : ℝ} (p : 0 ≤ b) (h : ∀ l i j, ‖Y l i j‖ ≤ b) (A : M) :
    ‖flat (columns Y A)‖ ≤ 64*b*‖flat A‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  rintro ⟨i,j⟩
  change ‖(∑ l, flat A l • Y l) i j‖ ≤ _
  rw [Matrix.sum_apply]
  calc
    _ ≤ ∑ _ : Entry 4, ‖flat A‖ * b := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [Matrix.smul_apply,smul_eq_mul,norm_mul]
      exact mul_le_mul (norm_le_pi_norm _ _) (h l i j) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [Entry,Idx];ring

variable {D X : M} {Y : Col}

def Small (D X : M) (Y : Col) : Prop :=
  ∀ (l : Entry 4) (i j : Idx 4), ‖(PrimeLift.slope D X (Y l) - Matrix.single l.1 l.2 (1 : ℂ)) i j‖ ≤ 1 / 2^10

def composite (D X : M) (Y : Col) := (PrimeLift.op D X).comp (columns Y)

theorem comparison (h : Small D X Y) (A : M) :
    ‖flat A‖ ≤ 2 * ‖flat (composite D X Y A)‖ := by
  let E := fun l => (PrimeLift.op D X) (Y l) - unit l
  have e : columns E A = composite D X Y A - A := by
    change (∑ l, flat A l • E l) = PrimeLift.op D X (∑ l, flat A l • Y l) - A
    simp only [E,smul_sub,Finset.sum_sub_distrib,map_sum,map_smul]
    rw [← recover A]
  have k := columns_bound (Y:=E) (b:=1/2^10) (by norm_num) h A
  rw [e] at k
  have z := norm_sub_le (flat (composite D X Y A)) (flat (composite D X Y A - A))
  rw [show flat (composite D X Y A)-flat (composite D X Y A-A) = flat A from
    show flat (composite D X Y A-(composite D X Y A-A)) = flat A by rw [sub_sub_cancel]] at z
  linarith only [k,z,norm_nonneg (flat A)]

theorem bijective (h : Small D X Y) : Function.Bijective (composite D X Y) := by
  have i : Function.Injective (composite D X Y) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro A e
    have k := comparison h A
    rw [e,show flat (0 : M) = 0 by rfl,norm_zero,mul_zero,norm_le_zero_iff] at k
    exact congrArg matrixOf k
  exact ⟨i,LinearMap.surjective_of_injective i⟩

theorem inverse (h : Small D X Y) (hy : ∀ l i j, ‖Y l i j‖ ≤ 2^26) :
    ∃ B : Pre 4, (∀ M, ‖B M‖ ≤ 2^33*‖flat M‖) ∧ ∀ H, B (slope D X H)=flat H := by
  let e := LinearEquiv.ofBijective (composite D X Y) (bijective h)
  let B : Pre 4 := {
    toFun := fun A => flat (columns Y (e.symm A))
    map_add' := by intros; rw [map_add,map_add,flat_add]
    map_smul' := by intros; rw [map_smul,map_smul,flat_smul]; rfl }
  have u (A : M) : PrimeLift.op D X (columns Y (e.symm A)) = A := e.apply_symm_apply _
  have is : Function.Surjective (PrimeLift.op D X) := fun A => ⟨_,u A⟩
  refine ⟨B,fun A => ?_,fun H => ?_⟩
  · have v := comparison h (e.symm A)
    change ‖flat (e.symm A)‖ ≤ 2 * ‖flat (PrimeLift.op D X (columns Y (e.symm A)))‖ at v
    rw [u] at v
    exact (columns_bound (by norm_num : (0:ℝ) ≤ 2^26) hy (e.symm A)).trans (by
      linarith only [v])
  · exact congrArg flat (LinearMap.injective_iff_surjective.mpr is (u (PrimeLift.op D X H)))


theorem valid_ball (h : Small D X Y) (hy : ∀ l i j, ‖Y l i j‖ ≤ 2^26)
    (hr : ∀ i j, ‖eqs D X i j‖ ≤ 1 / 2^110) :
    ∃ B : Pre 4, valid D (flat X) (1 / 2^76) B (1 / 2^77) 0 (2^34) := by
  obtain ⟨B,k,p⟩ := inverse h hy
  refine ⟨B,by norm_num,le_rfl,by norm_num,?_,?_,?_,by norm_num,by norm_num⟩
  · intro A S _ _ c hc a s
    have t : ‖flat (A+S)‖ ≤ c+c := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      rintro ⟨i,j⟩
      exact (norm_add_le _ _).trans (add_le_add (a i j) (s i j))
    exact (k (A+S)).trans (by linarith only [t])
  · rw [matrix_flat]
    have t : ‖flat (eqs D X)‖ ≤ 1 / 2^110 :=
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun l => hr l.1 l.2)
    exact (k _).trans (by linarith only [t])
  · intro H
    rw [matrix_flat,p,sub_self,norm_zero,zero_mul]

theorem close (h : Small D X Y) (hy : ∀ l i j, ‖Y l i j‖ ≤ 2^26)
    (hr : ∀ i j, ‖eqs D X i j‖ ≤ 1 / 2^110) :
    ∃ W, critical D W ∧ Function.Injective (linOp D W) ∧
      ∀ i j, ‖W i j-X i j‖ ≤ 1 / 2^76 := by
  obtain ⟨B,t⟩ := valid_ball h hy hr
  obtain ⟨w,a,c⟩ := (Ball.unique t).exists
  refine ⟨matrixOf w,c,Ball.regular t a,fun i j => ?_⟩
  have e := mem_closedBall.mp a
  rw [dist_eq_norm_sub] at e
  exact (norm_le_pi_norm (w-flat X) (i,j)).trans e

theorem realize (D X : M) (Y : Col)
    (hr : ∀ i j, ‖PrimeLift.eqs D X i j‖ ≤ 1 / 2^110)
    (hy : ∀ l i j, ‖Y l i j‖ ≤ 2^26)
    (h : ∀ (l : Entry 4) (i j : Idx 4),
      ‖(PrimeLift.slope D X (Y l) - Matrix.single l.1 l.2 (1 : ℂ)) i j‖ ≤ 1 / 2^10) :
    ∃ W, critical D W ∧ Function.Injective (linOp D W) ∧
      ∀ i j, ‖W i j-X i j‖ ≤ 1 / 2^43 := by
  obtain ⟨W,c,e,u⟩ := close h hy hr
  exact ⟨W,c,e,fun i j => (u i j).trans (by norm_num)⟩

#print axioms realize
end SP03.FlowFreeBound

