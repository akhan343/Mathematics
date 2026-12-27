module
public import RA18.AngleBounds
@[expose] public section

/-! Polar coordinates and the lower estimate for the weighted pair sum. -/
noncomputable section
open Matrix Finset Real
namespace RA18.Angle

variable {ι : Type*} [Fintype ι] {x y : ι → ℝ} {N : Matrix ι ι ℝ}

def plane (x y : ι → ℝ) : Matrix ι ι ℝ := vecMulVec x x + vecMulVec y y

omit [Fintype ι] in
theorem plane_apply (x y : ι → ℝ) (i j : ι) :
    plane x y i j = x i * x j + y i * y j := rfl

structure Data (x y : ι → ℝ) (N : Matrix ι ι ℝ) : Prop where
  x_norm : x ⬝ᵥ x = 1
  y_norm : y ⬝ᵥ y = 1
  ortho : x ⬝ᵥ y = 0
  neg : N.PosSemidef
  kill_x : N *ᵥ x = 0
  kill_y : N *ᵥ y = 0

theorem Data.cross (h : Data x y N) (i : ι) :
    ∑ j, plane x y i j * N i j = 0 := by
  calc
    _ = x i * (N *ᵥ x) i + y i * (N *ᵥ y) i := by
      simp only [plane_apply,mulVec,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
      exact sum_congr rfl (fun j _ => by ring)
    _ = _ := by rw [h.kill_x,h.kill_y]; simp

theorem Data.proj (h : Data x y N) (i : ι) :
    ∑ j, (plane x y i j)^2 = plane x y i i := by
  calc
    _ = (x i)^2 * (x ⬝ᵥ x) + 2*x i*y i*(x ⬝ᵥ y) + (y i)^2 * (y ⬝ᵥ y) := by
      simp only [plane_apply,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
      exact sum_congr rfl (fun j _ => by ring)
    _ = _ := by rw [h.x_norm,h.ortho,h.y_norm,plane_apply]; ring

theorem Data.polar (h : Data x y N) :
    ∃ r θ : ι → ℝ, (∑ i, r i ^ 2 = 2) ∧
      (∀ i, r i ^ 2 = plane x y i i) ∧
      (∀ i j, plane x y i j = r i * r j * cos (θ i - θ j)) ∧
      (∀ i, ∑ j, r j ^ 2 * sin (θ i - θ j) ^ 2 = 1) := by
  let z : ι → ℂ := fun i => ⟨x i, y i⟩
  let r := fun i => ‖z i‖
  let θ := fun i => Complex.arg (z i)
  have hx (i : ι) : r i * cos (θ i) = x i := Complex.norm_mul_cos_arg _
  have hy (i : ι) : r i * sin (θ i) = y i := Complex.norm_mul_sin_arg _
  have hp (i j : ι) : plane x y i j = r i * r j * cos (θ i - θ j) := by
    rw [plane_apply,← hx i,← hx j,← hy i,← hy j,cos_sub]
    ring
  have hd (i : ι) : r i ^ 2 = plane x y i i := by
    rw [hp,sub_self,cos_zero,sq,mul_one]
  refine ⟨r, θ, ?_, hd, hp, ?_⟩
  · simp only [hd,plane_apply,Finset.sum_add_distrib]
    change x ⬝ᵥ x + y ⬝ᵥ y = (2:ℝ)
    rw [h.x_norm,h.y_norm]
    norm_num
  intro i
  calc
    _ = sin (θ i)^2*(x ⬝ᵥ x) - 2*sin (θ i)*cos (θ i)*(x ⬝ᵥ y) +
        cos (θ i)^2*(y ⬝ᵥ y) := by
      simp only [dotProduct,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← hx j,← hy j,sin_sub]
      ring
    _ = _ := by rw [h.x_norm,h.y_norm,h.ortho]; simp

theorem lower (r θ g : ι → ℝ) (a : ℝ) (hr : ∑ i, r i ^ 2 = 2)
    (hg : ∀ i, g i ≤ a * r i ^ 2)
    (hs : ∀ i, ∑ j, r j ^ 2 * sin (θ i - θ j) ^ 2 = 1) :
    2*a*((∑ i, g i)-a) ≤ ∑ i, ∑ j, sin (θ i - θ j) ^ 2 * (g i * g j) := by
  have eval (f : ι → ℝ) :
      (∑ i, ∑ j, f i * r j ^ 2 * sin (θ i - θ j) ^ 2) = ∑ i, f i := by
    simp only [mul_assoc,← Finset.mul_sum,hs,mul_one]
  have flip : (∑ i, ∑ j, g j * r i ^ 2 * sin (θ i - θ j) ^ 2) = ∑ i, g i := by
    rw [Finset.sum_comm,← eval g]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← neg_sub,Real.sin_neg,neg_sq]
  have h : (∑ i, ∑ j, (
      a * (g i * r j ^ 2 * sin (θ i - θ j)^2) +
      a * (g j * r i ^ 2 * sin (θ i - θ j)^2) -
      a^2 * (r i ^ 2 * r j ^ 2 * sin (θ i - θ j)^2))) ≤
      ∑ i, ∑ j, sin (θ i - θ j)^2 * (g i * g j) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    linear_combination mul_nonneg (mul_nonneg (sub_nonneg.mpr (hg i))
      (sub_nonneg.mpr (hg j))) (sq_nonneg (sin (θ i - θ j)))
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at h
  rw [eval g,flip,eval (fun i => r i ^ 2),hr] at h
  linarith

#print axioms lower
end RA18.Angle
