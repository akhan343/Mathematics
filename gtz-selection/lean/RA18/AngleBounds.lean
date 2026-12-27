module
public import RA18.AngleNorm
@[expose] public section

/-! The rank-two trigonometric estimate. The third harmonic is tested
against the negative part. The second and fourth have nonpositive
contributions by positivity of the appropriate kernels. -/
noncomputable section
open Matrix Finset Real
namespace RA18.Angle

variable {ι : Type*} [Fintype ι] {N : Matrix ι ι ℝ}

theorem wave_eq (N : Matrix ι ι ℝ) (w t : ι → ℝ) :
    (∑ i, ∑ j, N i j * w i * w j * cos (t i - t j)) =
    (∑ i, ∑ j, N i j * (w i * cos (t i)) * (w j * cos (t j))) +
    (∑ i, ∑ j, N i j * (w i * sin (t i)) * (w j * sin (t j))) := by
  simp only [← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [cos_sub]
  ring

theorem wave_le (N : Matrix ι ι ℝ) (w t : ι → ℝ) :
    (∑ i, ∑ j, N i j * w i * w j * cos (t i - t j)) ≤
      size N * ∑ i, w i ^ 2 := by
  rw [wave_eq]
  refine (add_le_add (ray_sum N (fun i => w i * cos (t i)))
    (ray_sum N (fun i => w i * sin (t i)))).trans_eq ?_
  rw [← mul_add,← Finset.sum_add_distrib]
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]

theorem psd_sum (hn : N.PosSemidef) (w : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, N i j * w i * w j := by
  have h : 0 ≤ w ⬝ᵥ N *ᵥ w := by simpa using hn.dotProduct_mulVec_nonneg w
  simp only [dotProduct,mulVec,Finset.mul_sum] at h
  exact h.trans_eq (sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring)))

theorem wave_nn (hn : N.PosSemidef) (t : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, N i j * cos (t i - t j) := by
  have h := wave_eq N (fun _ => 1) t
  simp only [mul_one,one_mul] at h
  rw [h]
  exact add_nonneg (psd_sum hn _) (psd_sum hn _)

theorem row_wave_nn (w t : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, w i * w j * cos (t i - t j) := by
  have h : (vecMulVec w w).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star w
  exact wave_nn h t

theorem entry (u v d z : ℝ) :
    sin d ^ 2 * (u*v*cos d - z)^2 =
      u^2 * v^2 / 8 - u^2 * v^2 * cos (4*d) / 8 +
      z^2 / 2 - z^2 * cos (2*d) / 2 - (u*v*cos d) * z / 2 +
      z * u * v * cos (3*d) / 2 := by
  rw [show 4*d = 2*(2*d) by ring, cos_two_mul,cos_two_mul,cos_three_mul]
  linear_combination (u*v*cos d-z)^2 * sin_sq_add_cos_sq d

theorem wave_upper (r θ : ι → ℝ) (P N : Matrix ι ι ℝ)
    (hr : ∑ i, r i ^ 2 = 2)
    (hp : ∀ i j, P i j = r i * r j * cos (θ i - θ j))
    (hn : N.PosSemidef) (ho : ∑ i, ∑ j, P i j * N i j = 0) :
    ∑ i, ∑ j, sin (θ i - θ j) ^ 2 * (P i j - N i j)^2 ≤
      (1 + size N)^2 / 2 := by
  have h1 := row_wave_nn (fun i => (r i)^2) (fun i => 4 * θ i)
  have h2 := wave_nn (hn.hadamard hn) (fun i => 2 * θ i)
  simp only [hadamard_apply,← sq] at h2
  have h3 := wave_le N r (fun i => 3 * θ i)
  rw [hr] at h3
  have h4 : ∑ i, ∑ j, (r i)^2 * (r j)^2 = 4 := by
    simp only [← Finset.mul_sum,← Finset.sum_mul,hr]
    norm_num
  have he (i j : ι) :
      sin (θ i - θ j)^2 * (P i j - N i j)^2 =
        (r i)^2 * (r j)^2 / 8 -
        (r i)^2 * (r j)^2 * cos (4*θ i - 4*θ j) / 8 +
        (N i j)^2 / 2 - (N i j)^2 * cos (2*θ i - 2*θ j) / 2 -
        P i j * N i j / 2 + N i j * r i * r j * cos (3*θ i - 3*θ j) / 2 := by
    rw [hp,entry,mul_sub,mul_sub,mul_sub]
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div]
  linarith only [h1,h2,h3,h4,ho,size_sq N]

#print axioms wave_upper
end RA18.Angle
