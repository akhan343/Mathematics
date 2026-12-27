module
public import RA18.TensorEval
public import RA18.VolumeThree
@[expose] public section

/-! Computing the unnormalized characteristic polynomial of the
volume-sampled triple from the second and fourth moments. -/
open Matrix Finset
noncomputable section
namespace RA18.Fourth
open RA18.Cubic RA18.Volume
variable {ι : Type} [Fintype ι] (A : Frame ι 3) (d : ι → ℝ)

def v3 (i j k : ι) := mix (point (A i)) (point (A j)) (point (A k))
def v2 (i j : ι) := mix (point (A i)) (point (A j)) (R A d)
def v1 (i : ι) := mix (point (A i)) (R A d) (R A d)
def expect (F : ι → ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, d i * d j * d k * v3 A i j k * F i j k

lemma marginal (X Y : RA18.Fourth.Mat) :
    ∑ i, d i * mix X Y (point (A i)) = mix X Y (R A d) := by
  rw [R_sum,Cubic.last X Y _,Cubic.swap,mixSum]
  apply sum_congr rfl
  intro i _
  rw [scale,Cubic.swap _ X,Cubic.last X _ Y]

lemma v32 (i j : ι) : ∑ k, d k * v3 A i j k = v2 A d i j :=
  marginal A d _ _

lemma v21 (i : ι) : ∑ j, d j * v2 A d i j = v1 A d i := by
  simp only [v2,Cubic.last (point (A i)) _ (R A d),marginal,v1]

lemma v10 : ∑ i, d i * v1 A d i = 6 * (R A d).det := by
  simp_rw [v1,Cubic.swap (point _) (R A d),Cubic.last (R A d) (point _) (R A d)]
  rw [marginal,Cubic.diag]

lemma expect2 (g : ι → ι → ℝ) :
    expect A d (fun i j _ => g i j) =
      ∑ i, ∑ j, d i * d j * v2 A d i j * g i j := by
  unfold expect
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← v32,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro k _
  ring

lemma expect1 (g : ι → ℝ) :
    expect A d (fun i _ _ => g i) = ∑ i, d i * v1 A d i * g i := by
  rw [expect2 A d (fun i _ => g i)]
  apply sum_congr rfl
  intro i _
  rw [← v21,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  ring

lemma expect_last (g : ι → ι → ι → ℝ) :
    expect A d (fun i j k => g i k j) = expect A d g := by
  unfold expect
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [v3,v3,Cubic.last]
  ring

lemma expect_swap (g : ι → ι → ι → ℝ) :
    expect A d (fun i j k => g j i k) = expect A d g := by
  unfold expect
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [v3,v3,Cubic.swap]
  ring

lemma expect3 : expect A d (v3 A) = tri (T A d) (T A d) (T A d) := by
  rw [tri_T1]
  simp_rw [tri_T2,tri_T3,tri_pure,Finset.mul_sum]
  simp [expect,v3,sq,mul_assoc]

lemma second : expect A d (fun i j _ => v2 A d i j) =
    tri (T A d) (T A d) (pure (R A d)) := by
  rw [expect2,tri_T1]
  simp_rw [tri_T2,tri_pure,Finset.mul_sum]
  simp [v2,sq,mul_assoc]

lemma first : expect A d (fun i _ _ => v1 A d i) =
    tri (T A d) (pure (R A d)) (pure (R A d)) := by
  rw [expect1,tri_T1]
  simp_rw [tri_pure]
  simp [v1,sq,mul_assoc]

lemma zeroth : expect A d (fun _ _ _ => (R A d).det) = 6 * (R A d).det^2 := by
  rw [expect1 A d (fun _ => _),← Finset.sum_mul,v10]
  ring

lemma expansion (t : ℝ) :
    expect A d (fun i j k =>
      (point (A i) + point (A j) + point (A k) - t • R A d).det) =
      6 * objective (T A d) (R A d) t := by
  have he : expect A d (fun i j k =>
      (point (A i) + point (A j) + point (A k) - t • R A d).det) =
      expect A d (v3 A) - t * (expect A d (fun i j _ => v2 A d i j) +
          expect A d (fun i _ k => v2 A d i k) + expect A d (fun _ j k => v2 A d j k)) +
      t^2 / 2 * (expect A d (fun i _ _ => v1 A d i) +
          expect A d (fun _ j _ => v1 A d j) + expect A d (fun _ _ k => v1 A d k)) -
      t^3 * expect A d (fun _ _ _ => (R A d).det) := by
    simp only [expect,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    rw [Cubic.shift]
    unfold v1 v2 v3
    ring
  rw [he,expect_swap A d (fun i _ k => v2 A d i k),
    expect_last A d (fun i j _ => v2 A d i j),expect_last A d (fun _ j _ => v1 A d j),
    expect_swap A d (fun i _ _ => v1 A d i),expect3,second,first,zeroth]
  unfold objective pure
  dsimp
  ring

variable [DecidableEq ι]

theorem average_det (t : ℝ) :
    (∑ S ∈ powersetCard 3 (univ : Finset ι), mass A d S *
      (realGram A S - t • R A d).det) = objective (T A d) (R A d) t := by
  apply mul_left_cancel₀ (show (6:ℝ) ≠ 0 by norm_num)
  rw [← expansion]
  symm
  unfold expect
  apply triple_count
  · intro i j k
    dsimp only
    rw [v3,v3,Cubic.swap,add_comm (point (A i)) (point (A j))]
    ring
  · intro i j k
    dsimp only
    rw [v3,v3,Cubic.last,show point (A i)+point (A j)+point (A k) =
      point (A i)+point (A k)+point (A j) by abel]
    ring
  · intro i k; rw [v3,repeated]; ring
  intro i _ j _ k _ hij hik hjk
  simp only [mass,realGram,prod_insert,sum_insert,hij,hik,hjk,mem_insert,mem_singleton,
    not_false_eq_true,or_self,prod_singleton,sum_singleton]
  unfold v3
  change _ * (point (A i)+(point (A j)+point (A k))).det *
    (point (A i)+(point (A j)+point (A k))-t • R A d).det = _
  rw [← add_assoc,three_points]
  ring

#print axioms average_det
end RA18.Fourth
