module
public import RA18.AngleNorm
@[expose] public section

/-! Orthogonal symmetrization of a paired tensor against the
fourth tensor of a real vector family. -/
noncomputable section
open Finset Matrix
namespace RA18.Volume.FlagVar
variable {κ : Type*} [Fintype κ]

abbrev Tensor (κ : Type*) := κ → κ → κ → κ → ℝ

def ip (A B : Matrix κ κ ℝ) : ℝ := ∑ a, ∑ b, A a b * B a b
def iv (X Y : Tensor κ) : ℝ := ∑ a, ∑ b, ∑ c, ∑ d, X a b c d * Y a b c d

def paired (A : Matrix κ κ ℝ) : Tensor κ :=
  fun a b c d => A a b * A c d

def cross (X : Tensor κ) : Tensor κ :=
  fun a b c d => X a c b d

def lastPair (X : Tensor κ) : Tensor κ :=
  fun a b c d => X a d c b

theorem iv_add (A B C : Tensor κ) : iv (A+B) C = iv A C + iv B C := by
  simp only [iv,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem iv_sub (A B C : Tensor κ) : iv (A-B) C = iv A C - iv B C := by
  simp only [iv,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem iv_swap (A B : Tensor κ) : iv A B = iv B A := by
  simp only [iv,mul_comm]

theorem iv_right_add (A B C : Tensor κ) : iv A (B+C) = iv A B + iv A C := by
  simp only [iv,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem iv_right_sub (A B C : Tensor κ) : iv A (B-C) = iv A B - iv A C := by
  simp only [iv,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem iv_nn (A : Tensor κ) : 0 ≤ iv A A := by
  simp only [iv,← sq]
  positivity

theorem iv_cross (A B : Tensor κ) : iv (cross A) (cross B) = iv A B := by
  unfold iv cross
  exact sum_congr rfl fun a _ => Finset.sum_comm

theorem iv_last (A B : Tensor κ) : iv (lastPair A) (lastPair B) = iv A B := by
  unfold iv lastPair
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

theorem iv_pair (A B : Matrix κ κ ℝ) : iv (paired A) (paired B) = (ip A B)^2 := by
  unfold ip iv paired
  rw [sq]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem iv_other (A : Matrix κ κ ℝ) (hA : ∀ i j, A i j = A j i) :
    iv (paired A) (lastPair (paired A)) = iv (paired A) (cross (paired A)) := by
  unfold iv paired lastPair cross
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  dsimp only
  rw [hA d c, hA d _]

theorem iv_third (A : Matrix κ κ ℝ) (hA : ∀ i j, A i j = A j i) :
    iv (cross (paired A)) (lastPair (paired A)) = iv (paired A) (cross (paired A)) := by
  rw [← iv_cross,show cross (cross (paired A)) = paired A from rfl]
  have he : cross (lastPair (paired A)) = lastPair (paired A) := by
    funext a b c d
    simp only [cross,lastPair,paired]
    rw [hA c b]
  rw [he,iv_other A hA]

/-- The quadratic estimate from the three pairings. -/
theorem tensor_bound (A : Matrix κ κ ℝ) (hA : ∀ i j, A i j = A j i)
    (T : Tensor κ) (h₁ : cross T = T) (h₂ : lastPair T = T) :
    6*iv T (paired A) - (ip A A)^2 - 2*iv (paired A) (cross (paired A)) ≤
      3*iv T T := by
  let U := paired A
  let V := cross U
  let W := lastPair U
  have h := iv_nn (T+T+T-U-V-W)
  simp only [iv_add,iv_sub,iv_right_add,iv_right_sub] at h
  have hv : iv T V = iv T U := by
    simpa only [h₁] using iv_cross T U
  have hw : iv T W = iv T U := by
    simpa only [h₂] using iv_last T U
  have hVV : iv V V = iv U U := iv_cross U U
  have hWW : iv W W = iv U U := iv_last U U
  have hUW : iv U W = iv U V := iv_other A hA
  have hVW : iv V W = iv U V := iv_third A hA
  have hU : iv U U = (ip A A)^2 := iv_pair _ _
  rw [iv_swap U T,iv_swap V T,iv_swap W T,iv_swap V U,iv_swap W U,iv_swap W V,
    hv,hw,hVV,hWW,hUW,hVW,hU] at h
  change 6 * iv T U - (ip A A)^2 - 2*iv U V ≤ _
  linarith only [h]

#print axioms tensor_bound
end RA18.Volume.FlagVar
