module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
@[expose] public section

/-! Frobenius and row estimates for the negative part of a symmetric matrix. -/
noncomputable section
open Matrix Finset
namespace RA18.Angle

variable {ι : Type*} [Fintype ι] {N : Matrix ι ι ℝ}

/-- Frobenius norm for the local rank-two estimate. -/
def size (N : Matrix ι ι ℝ) : ℝ := Real.sqrt (∑ i, ∑ j, N i j ^ 2)

theorem size_nn (N : Matrix ι ι ℝ) : 0 ≤ size N := Real.sqrt_nonneg _

theorem size_sq (N : Matrix ι ι ℝ) : size N ^ 2 = ∑ i, ∑ j, N i j ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem ray (N : Matrix ι ι ℝ) (w : ι → ℝ) :
    w ⬝ᵥ N *ᵥ w ≤ size N * (w ⬝ᵥ w) := by
  have hn : 0 ≤ w ⬝ᵥ w := by
    simp only [dotProduct,← sq]
    positivity
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι))
    (fun x => N x.1 x.2) (fun x => w x.1 * w x.2)
  have he : ∑ i, ∑ j, N i j * (w i * w j) = w ⬝ᵥ N *ᵥ w := by
    simp only [dotProduct,mulVec,Finset.mul_sum]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))
  have hs : ∑ i, ∑ j, (w i * w j)^2 = (w ⬝ᵥ w)^2 := by
    simp only [dotProduct,mul_pow,← Finset.mul_sum,← Finset.sum_mul,← sq]
  simp only [Fintype.sum_prod_type,he,hs,← size_sq,← mul_pow] at h
  nlinarith only [h,mul_nonneg (size_nn N) hn]

theorem ray_sum (N : Matrix ι ι ℝ) (w : ι → ℝ) :
    (∑ i, ∑ j, N i j * w i * w j) ≤ size N * ∑ i, w i ^ 2 := by
  have h := ray N w
  simp only [dotProduct,mulVec,Finset.mul_sum,← sq] at h
  rw [Finset.mul_sum]
  exact le_trans (le_of_eq (sum_congr rfl (fun i _ => sum_congr rfl
    (fun j _ => show N i j * w i * w j = w i * (N i j * w j) by ring)))) h

omit [Fintype ι] in
theorem symm_entry (hn : N.PosSemidef) (i j : ι) : N j i = N i j := by
  simpa using hn.isHermitian.apply i j

theorem row_bound (hn : N.PosSemidef) (i : ι) :
    ∑ j, N i j ^ 2 ≤ size N * N i i := by
  classical
  let w := N i
  let d := w ⬝ᵥ w
  have hd : ∑ j, N i j ^ 2 = d := by simp only [d,w,dotProduct,sq]
  rw [hd]
  have hh : 0 ≤ d := hd ▸ by positivity
  rcases (size_nn N).eq_or_lt with hz|hp
  · have hle := single_le_sum (f := fun a => ∑ j, N a j ^ 2)
      (fun a (_ : a ∈ (univ : Finset ι)) => by positivity) (mem_univ i)
    rw [hd,← size_sq,← hz] at hle
    rw [← hz]; linarith
  let v : ι → ℝ := Pi.single i (size N)
  have hv : N *ᵥ v = size N • w := by
    ext j
    rw [show v = Pi.single i (size N) from rfl,mulVec_single]
    simp only [Pi.smul_apply,smul_eq_mul,w]
    change N j i * size N = size N * N i j
    rw [symm_entry hn i j]
    ring
  have h0 : 0 ≤ (v-w) ⬝ᵥ N *ᵥ (v-w) := by
    simpa using hn.dotProduct_mulVec_nonneg (v-w)
  have h1 : (N *ᵥ w) i = d := rfl
  have h2 : N i i = w i := rfl
  rw [mulVec_sub,hv,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h0
  have h3 : v ⬝ᵥ w = size N * w i := by simp [v]
  have h4 : v ⬝ᵥ N *ᵥ w = size N * d := by rw [← h1]; simp [v]
  rw [h3,h4] at h0
  apply le_of_mul_le_mul_left _ hp
  rw [h2]
  unfold d at *
  nlinarith only [h0,ray N w]

#print axioms row_bound
end RA18.Angle
