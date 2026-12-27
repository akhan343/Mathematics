module
public import RA18.FlagVarMoments
@[expose] public section
/-! Angular variance and the incompatibility between real fourth
tensors and a two-point inclusion test at cardinality twenty. -/
noncomputable section
open Finset Matrix
namespace RA18.Volume.FlagVar
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]

theorem ip_trace (B : Matrix κ κ ℝ) (hs : ∀ i j, B i j = B j i) :
    ip B B = (B^2).trace := by
  simp only [ip,sq,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [hs a b]

theorem iv_trace (B : Matrix κ κ ℝ) (hs : ∀ i j, B i j = B j i) :
    iv (paired B) (cross (paired B)) = (B^4).trace := by
  rw [show B^4 = (B*B)*(B*B) by rw [← sq,← sq,← pow_mul]]
  simp only [iv,paired,cross,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [hs d b,hs b a]
  ring

def test (u : ι → κ → ℝ) (i j : ι) : ℝ := 2*(u i ⬝ᵥ u j)^2 - 1

theorem test_mean (p : ι → ℝ) (u : ι → κ → ℝ) (hp : ∑ i, p i = 1) :
    (∑ i, ∑ j, p i * p j * test u i j) = 2*((cov p u)^2).trace - 1 := by
  have he (i j : ι) : p i * p j * test u i j =
      2 * (p i * p j * (u i ⬝ᵥ u j)^2) - p i * p j := by unfold test; ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,hp,mul_one]
  rw [← cov_sq,ip_trace _ (cov_symm _ _)]

theorem angle (p : ι → ℝ) (u : ι → κ → ℝ) (hn : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) :
    let B := cov p u
    (2*(B^2).trace-1)^2 + 8/3*((B^2).trace^2 - (B^4).trace) ≤
      ∑ i, ∑ j, p i * p j * (test u i j)^2 := by
  have he (i j : ι) : p i * p j * (test u i j)^2 =
      4 * (p i * p j * (u i ⬝ᵥ u j)^4) -
      4 * (p i * p j * (u i ⬝ᵥ u j)^2) + p i * p j := by unfold test; ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hp,mul_one]
  rw [← cov_sq,ip_trace _ (cov_symm _ _)]
  have hh := fourth_lower p u hn hp
  dsimp only at hh ⊢
  rw [ip_trace _ (cov_symm _ _),iv_trace _ (cov_symm _ _)] at hh
  linarith only [hh]

theorem at_twenty (p : ι → ℝ) (u : ι → κ → ℝ) (hn : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) :
    let B := cov p u
    (∑ i, ∑ j, p i * p j * ((1 - test u i j) * (1 + 19 * test u i j))) ≤
      1 + 18*(2*(B^2).trace-1) -
        19*((2*(B^2).trace-1)^2 + 8/3*((B^2).trace^2 - (B^4).trace)) := by
  have he (i j : ι) : p i * p j * ((1 - test u i j) * (1 + 19 * test u i j)) =
      p i * p j + 18 * (p i * p j * test u i j) -
      19 * (p i * p j * (test u i j)^2) := by ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hp,mul_one]
  rw [test_mean p u hp]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (angle p u hn hp) (by norm_num)) _

#print axioms angle
#print axioms at_twenty
end RA18.Volume.FlagVar
