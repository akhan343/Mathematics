module
public import RA18.FourthDefs
public import RA18.Mixed
@[expose] public section
/-! The determinant contraction of a fourth tensor as a sum of squared
polarized determinants. -/
open Matrix Finset
noncomputable section
namespace RA18.Fourth

open RA18.Cubic
def pure (A : Mat) := sqr (flat A)

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 8000 in
lemma D_mix (A B C : Mat) :
    ∑ i, ∑ j, ∑ k, D i j k * flat A i * flat B j * flat C k = mix A B C := by
  simp [Fintype.sum_prod_type,D,eps,Fin.sum_univ_succ,flat,mix,det_fin_three]
  ring

lemma tri_pure (A B C : Mat) :
    tri (pure A) (pure B) (pure C) = mix A B C ^ 2 := by
  rw [sq,← D_mix]
  unfold tri
  conv_lhs =>
    enter [2,i,2,x,2,j]
    rw [sum_comm]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  conv_lhs =>
    enter [2,i,2,j]
    rw [sum_comm]
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  simp only [pure,sqr,Matrix.of_apply]
  ring

variable {ι : Type} [Fintype ι]

lemma T_sum (A : Frame ι 3) (d : ι → ℝ) :
    T A d = ∑ i, d i • pure (point (A i)) := by
  ext j k
  simp [T,Matrix.sum_apply,pure,sqr,point,flat,vv,vecMulVec,mul_assoc]

lemma R_sum (A : Frame ι 3) (d : ι → ℝ) :
    R A d = ∑ i, d i • point (A i) := by
  ext j k
  simp [R,Matrix.sum_apply,point,vecMulVec,mul_assoc]

lemma tri_T1 (A : Frame ι 3) (d : ι → ℝ) (Y Z : Op) :
    tri (T A d) Y Z = ∑ i, d i * tri (pure (point (A i))) Y Z := by
  rw [T_sum]
  unfold tri
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  simp_rw [show ∀ x x' y y' z z',
      ∑ i, D x y z * D x' y' z' * (d i * pure (point (A i)) x x') * Y y y' * Z z z' =
      ∑ i, d i * (D x y z * D x' y' z' * pure (point (A i)) x x' * Y y y' * Z z z')
    from fun _ _ _ _ _ _ => sum_congr rfl fun _ _ => by ring]
  symm
  conv_lhs =>
    rw [sum_comm]
    enter [2,i]
    rw [sum_comm]
    enter [2,i']
    rw [sum_comm]
    enter [2,j]
    rw [sum_comm]
    enter [2,j']
    rw [sum_comm]
    enter [2,k]
    rw [sum_comm]

lemma tri_T2 (A : Frame ι 3) (d : ι → ℝ) (X Z : Op) :
    tri X (T A d) Z = ∑ i, d i * tri X (pure (point (A i))) Z := by
  rw [T_sum]
  unfold tri
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  simp_rw [show ∀ x x' y y' z z',
      ∑ i, D x y z * D x' y' z' * X x x' * (d i * pure (point (A i)) y y') * Z z z' =
      ∑ i, d i * (D x y z * D x' y' z' * X x x' * pure (point (A i)) y y' * Z z z')
    from fun _ _ _ _ _ _ => sum_congr rfl fun _ _ => by ring]
  symm
  conv_lhs =>
    rw [sum_comm]
    enter [2,i]
    rw [sum_comm]
    enter [2,i']
    rw [sum_comm]
    enter [2,j]
    rw [sum_comm]
    enter [2,j']
    rw [sum_comm]
    enter [2,k]
    rw [sum_comm]

lemma tri_T3 (A : Frame ι 3) (d : ι → ℝ) (X Y : Op) :
    tri X Y (T A d) = ∑ i, d i * tri X Y (pure (point (A i))) := by
  rw [T_sum]
  unfold tri
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  simp_rw [show ∀ x x' y y' z z',
      ∑ i, D x y z * D x' y' z' * X x x' * Y y y' * (d i * pure (point (A i)) z z') =
      ∑ i, d i * (D x y z * D x' y' z' * X x x' * Y y y' * pure (point (A i)) z z')
    from fun _ _ _ _ _ _ => sum_congr rfl fun _ _ => by ring]
  symm
  conv_lhs =>
    rw [sum_comm]
    enter [2,i]
    rw [sum_comm]
    enter [2,i']
    rw [sum_comm]
    enter [2,j]
    rw [sum_comm]
    enter [2,j']
    rw [sum_comm]
    enter [2,k]
    rw [sum_comm]

end RA18.Fourth

