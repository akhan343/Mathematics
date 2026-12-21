module
public import SP03.JetFrameEntries
public import SP03.JetFrameReduced

/-! Elimination of the diagonal square roots in all nine free blocks. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix DiagPole
set_option maxHeartbeats 3500000
variable {a b : Four} {n v : Tall} {d : Idx 4 → ℂ}

def cross (a b : Four) (n : Tall) (P : Four) (y : Tall) : B ℂ := nᵀ*(b*b-a*a)*(P*y)

theorem third_times (a b : Four) (n : Tall) (S : B ℂ) (P : Four) (y : Tall) :
    (third a b n S)ᵀ * (P*y) = (-e) • (S * cross a b n P y) := by
  rw [third,transpose_transpose,Matrix.smul_mul,Matrix.mul_assoc]
  rfl

theorem fourth_times (a b : Four) (n v : Tall) (S : B ℂ) (P : Four) (y : Tall) :
    (fourth a b n v S)ᵀ * (P*y) =
      (e/2) • (cross a b v P y - cross a b v (a*b) n * S * cross a b n P y) := by
  rw [fourth,transpose_transpose,Matrix.smul_mul,Matrix.sub_mul]
  simp only [cross,Matrix.mul_assoc]

theorem cross_P (h : AlgebraicIndependent ℚ d) (X Y : Tall) :
    cross (aD d) (bD d) (normalizeDelta d*X) (aD d*bD d) (normalizeDelta d*Y) =
      Xᵀ*(aD d*bD d)*Y := by
  rw [cross,← delta,product_eq,← Matrix.mul_assoc (diagonal _),commute,
    Matrix.mul_assoc (normalizeDelta d),normalized_pair h,Matrix.mul_assoc]

theorem cross_A (h : AlgebraicIndependent ℚ d) (X Y : Tall) :
    cross (aD d) (bD d) (normalizeDelta d*X) (aD d*aD d+bD d*bD d) (normalizeDelta d*Y) =
      Xᵀ*(aD d*aD d+bD d*bD d)*Y := by
  rw [cross,← delta,sum_eq,← Matrix.mul_assoc (diagonal _),commute,
    Matrix.mul_assoc (normalizeDelta d),normalized_pair h,Matrix.mul_assoc]

theorem top_w (a b : Four) (n v : Tall) (S : B ℂ) (x : Tall) :
    -((minus (fourth a b n v S))ᵀ * (std 4 ℂ * (double a b * w a b x))) =
      (-e/2) • (cross a b v (a*a+b*b) x - cross a b v (a*b) n*S*cross a b n (a*a+b*b) x) := by
  rw [upper_w,fourth_times,neg_div,neg_smul]

theorem top_r (u : Dual a b n v) (S : B ℂ) :
    (minus (fourth a b n v S))ᵀ * (std 4 ℂ * (double a b * r a b v)) =
      -(cross a b v (a*b) v-cross a b v (a*b) n*S*cross a b n (a*b) v) := by
  rw [upper_r u.ab,fourth_times,smul_smul,show 2*e*(e/2)= -1 by
    rw [show 2*e*(e/2)=e^2 by ring,e2],neg_one_smul]

theorem next_w (a b : Four) (n : Tall) (S : B ℂ) (x : Tall) :
    -((minus (third a b n S))ᵀ * (std 4 ℂ * (double a b * w a b x))) =
      e • (S * cross a b n (a*a+b*b) x) := by
  rw [upper_w,third_times,neg_smul,neg_neg]

theorem next_r (u : Dual a b n v) (S : B ℂ) :
    (minus (third a b n S))ᵀ * (std 4 ℂ * (double a b * r a b v)) =
      (2:ℂ) • (S * cross a b n (a*b) v) := by
  rw [upper_r u.ab,third_times,smul_smul,show 2*e*(-e)=(2:ℂ) by
    rw [show 2*e*(-e)= -2*e^2 by ring,e2];ring]

end SP03.Series.JetFrame
end
