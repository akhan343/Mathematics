module
public import SP03.DiagPoleCancel

/-! Reconstruction in the original bilinear form, with no generic-denominator assumptions. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPole
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 2500000

structure Frame {K : Type} [Field K] (L R : M K) (i : K) : Prop where
  left : Lᵀ * std 4 K * L = J K
  right : Rᵀ * std 4 K * R = J K
  metric : Rᵀ * R = G K
  eig : std 4 K * L = L * H i

variable {K : Type} [Field K]
def back (L : M K) := -J K * Lᵀ * std 4 K
theorem back_left {L : M K} (a : Lᵀ * std 4 K * L=J K) : back L * L=1 := by
  rw [back,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Lᵀ,a,Matrix.neg_mul,J_sq,neg_neg]
theorem back_right {L : M K} (a : Lᵀ * std 4 K * L=J K) : L * back L=1 :=
  mul_eq_one_comm.mp (back_left a)
theorem opposite {L : M K} (a : Lᵀ * std 4 K * L=J K) : L * J K * Lᵀ=std 4 K := by
  have z := back_right a
  rw [back,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_neg,Matrix.neg_mul] at z
  have w := congrArg (fun x : M K => x * std 4 K) z
  simpa only [Matrix.neg_mul,Matrix.mul_assoc,std_square,Matrix.mul_neg,Matrix.mul_one,neg_neg,
    Matrix.one_mul] using w

namespace Frame
variable {L R : M K} {i : K} (a : Frame L R i)
include a

theorem sp {Y : M K} (b : Yᵀ * J K * Y=J K) : Sp (L * Y * Rᵀ) := by
  rw [Sp,transpose_mul,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (std 4 K),← Matrix.mul_assoc Lᵀ,← Matrix.mul_assoc Lᵀ,
    a.left,← Matrix.mul_assoc (J K),← Matrix.mul_assoc Yᵀ,← Matrix.mul_assoc Yᵀ,
    b,← Matrix.mul_assoc,opposite a.right]

theorem critical_pair [CharZero K] {Y T : M K}
    (b : Yᵀ * J K * Y=J K) (k : skew T) :
    critical (L * (Y * G K + H i * Y * T) * back R) (L * Y * Rᵀ) := by
  let S := (back R)ᵀ * T * back R
  have u : skew S := by simp [skew,S,show Tᵀ= -T from k,Matrix.mul_assoc]
  have p : Rᵀ * (back R)ᵀ=1 := by rw [← transpose_mul,back_left a.right,transpose_one]
  have v : L * (Y*G K+ H i*Y*T) * back R =
      L*Y*Rᵀ + std 4 K * (L*Y*Rᵀ) * S := by
    rw [← a.metric,Matrix.mul_add,Matrix.add_mul]
    simp only [S,Matrix.mul_assoc]
    rw [back_right a.right,Matrix.mul_one,← Matrix.mul_assoc Rᵀ,p,Matrix.one_mul,
      ← Matrix.mul_assoc (std 4 K),a.eig,Matrix.mul_assoc]
  rw [polynomial_system]
  have c := a.sp b
  exact ⟨c,by rw [multiplier_extract c v u]; simp [skew,show Sᵀ= -S from u]⟩
end Frame

end SP03.Series.DiagPole
end
