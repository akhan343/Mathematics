module
public import RA18.FlagVarTensor
@[expose] public section

/-! A quantitative lower bound on the fourth angular moment. -/
noncomputable section
open Finset Matrix
namespace RA18.Volume.FlagVar
variable {κ ι : Type*} [Fintype κ] [Fintype ι]

def cov (p : ι → ℝ) (u : ι → κ → ℝ) : Matrix κ κ ℝ :=
  ∑ i, p i • vecMulVec (u i) (u i)

def fourth (p : ι → ℝ) (u : ι → κ → ℝ) : Tensor κ :=
  ∑ i, p i • paired (vecMulVec (u i) (u i))

omit [Fintype κ] in
theorem cov_symm (p : ι → ℝ) (u : ι → κ → ℝ) (a b : κ) :
    cov p u a b = cov p u b a := by
  simp only [cov,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype κ] in
theorem fourth_symm (p : ι → ℝ) (u : ι → κ → ℝ) :
    cross (fourth p u) = fourth p u ∧ lastPair (fourth p u) = fourth p u := by
  constructor <;> funext a b c d <;>
    simp only [cross,lastPair,fourth,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      paired,vecMulVec_apply] <;> exact sum_congr rfl fun _ _ => by ring

theorem ip_self (u v : κ → ℝ) :
    ip (vecMulVec u u) (vecMulVec v v) = (u ⬝ᵥ v)^2 := by
  simp only [ip,vecMulVec_apply,dotProduct,sq,Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem ip_cov (p : ι → ℝ) (u : ι → κ → ℝ) (B : Matrix κ κ ℝ) :
    ip (cov p u) B = ∑ i, p i * ip (vecMulVec (u i) (u i)) B := by
  simp only [ip,cov,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  conv_rhs => simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem iv_fourth (p : ι → ℝ) (u : ι → κ → ℝ) (V : Tensor κ) :
    iv (fourth p u) V =
    ∑ i, p i * iv (paired (vecMulVec (u i) (u i))) V := by
  simp only [iv,fourth,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun c _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem fourth_sq (p : ι → ℝ) (u : ι → κ → ℝ) :
    iv (fourth p u) (fourth p u) =
    ∑ i, ∑ j, p i * p j * (u i ⬝ᵥ u j)^4 := by
  rw [iv_fourth]
  refine sum_congr rfl fun i _ => ?_
  rw [iv_swap,iv_fourth,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [iv_pair,ip_self,dotProduct_comm (u j)]
  ring

theorem cov_sq (p : ι → ℝ) (u : ι → κ → ℝ) :
    ip (cov p u) (cov p u) =
    ∑ i, ∑ j, p i * p j * (u i ⬝ᵥ u j)^2 := by
  have swap (A B : Matrix κ κ ℝ) : ip A B = ip B A := by simp only [ip,mul_comm]
  rw [ip_cov]
  refine sum_congr rfl fun i _ => ?_
  rw [swap,ip_cov,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [ip_self,dotProduct_comm (u j)]
  ring

theorem average_sq (p f : ι → ℝ) (hn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) :
    (∑ i, p i * f i)^2 ≤ ∑ i, p i * f i ^ 2 := by
  let c := ∑ i, p i * f i
  have h : 0 ≤ ∑ i, (p i * f i ^ 2 - 2*c*(p i*f i) + c^2 * p i) := by
    refine sum_nonneg fun i _ => ?_
    linear_combination mul_nonneg (hn i) (sq_nonneg (f i-c))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hp] at h
  unfold c at h
  linarith only [h]

theorem fourth_cov (p : ι → ℝ) (u : ι → κ → ℝ) (hn : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) :
    (ip (cov p u) (cov p u))^2 ≤ iv (fourth p u) (paired (cov p u)) := by
  rw [ip_cov,iv_fourth]
  simp only [iv_pair]
  exact average_sq p (fun i => ip (vecMulVec (u i) (u i)) (cov p u)) hn hp

theorem fourth_lower (p : ι → ℝ) (u : ι → κ → ℝ) (hn : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) :
    let B := cov p u
    5*(ip B B)^2 - 2*iv (paired B) (cross (paired B)) ≤
      3 * ∑ i, ∑ j, p i * p j * (u i ⬝ᵥ u j)^4 := by
  have h := tensor_bound _ (cov_symm p u) _
    (fourth_symm p u).1 (fourth_symm p u).2
  rw [fourth_sq] at h
  dsimp only
  linarith only [h,fourth_cov p u hn hp]

#print axioms fourth_lower
end RA18.Volume.FlagVar
