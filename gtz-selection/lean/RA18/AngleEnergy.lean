module
public import RA18.AngleCircle
@[expose] public section

/-! The compressed energy of a circle transform is at least one.
The square remainder will also handle a large atom. -/
noncomputable section
open Matrix Finset Complex
open scoped ComplexConjugate
namespace RA18.Angle.Circle
variable {ι : Type*} [Fintype ι] {x y : ι → ℝ} {N : Matrix ι ι ℝ}

def energy (P : Matrix ι ι ℝ) (f : ι → ℂ) :=
  ∑ i, ∑ j, P i j ^ 2 * dp (f i) (f j)

structure Angles (P : Matrix ι ι ℝ) (w : ι → ℝ) (z : ι → ℂ) : Prop where
  total : ∑ i, w i = 1
  diag : ∀ i, 2*w i = P i i
  unit : ∀ i, normSq (z i) = 1
  centre : mean w z = 0
  entry : ∀ i j, P i j ^ 2 = 2*w i*w j*(1+dp (z i) (z j))

theorem angles (h : Data x y N) : ∃ w z, Angles (plane x y) w z := by
  obtain ⟨r,θ,hr,hd,hp,hθ⟩ := h.polar
  let z := fun i => (⟨Real.cos (2*θ i),Real.sin (2*θ i)⟩:ℂ)
  let w := fun i => r i ^ 2 / 2
  have he (i j : ι) : dp (z i) (z j) = Real.cos (2*(θ i-θ j)) := by
    rw [mul_sub,Real.cos_sub]
    rfl
  refine ⟨w,z,by unfold w; rw [← Finset.sum_div,hr]; norm_num,?_,?_,?_,?_⟩
  · intro i
    unfold w
    rw [hd]; ring
  · intro i
    simp only [z,normSq_apply,← sq]
    exact Real.cos_sq_add_sin_sq _
  · have hm (i) : ∑ j, w j * dp (z i) (z j) = 0 := by
      have e (j) : w j * dp (z i) (z j) =
          r j^2/2 - r j^2 * Real.sin (θ i-θ j)^2 := by
        rw [he,Real.cos_two_mul]
        unfold w
        linear_combination r j ^ 2 * Real.sin_sq_add_cos_sq (θ i - θ j)
      simp only [e,Finset.sum_sub_distrib,← Finset.sum_div,hr,hθ]
      norm_num
    rw [← normSq_eq_zero,mean_sq]
    simp only [mul_assoc,← Finset.mul_sum,hm,mul_zero,sum_const_zero]
  intro i j
  rw [hp,he,Real.cos_two_mul]
  unfold w
  ring

def remainder (w : ι → ℝ) (z f : ι → ℂ) (a : ℂ) :=
  mean w (fun i => z i*f i) + a*mean w f

theorem transformed {P : Matrix ι ι ℝ} {w : ι → ℝ} {z : ι → ℂ}
    (h : Angles P w z) {a : ℂ} {f : ι → ℂ} (hf : ∀ i, Mob a (z i) (f i)) :
    energy P f = 1 + normSq (remainder w z f a) := by
  obtain ⟨hm,hc⟩ := mob_mean w z f a h.total h.centre h.unit hf
  rw [remainder,← mob_identity a _ _ _ hm hc,mean_sq,mean_sq,mean_sq,energy]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h.entry]
  linear_combination w i*w j*product (z i) (z j) (f i) (f j)

#print axioms transformed
#print axioms angles
end RA18.Angle.Circle
