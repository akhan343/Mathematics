module
public import SP03.SymTracePlaceLeading
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The determinant factorization detects the dimension of the nonzero
spectral summand, including multiplicities. The cubic formula uses the
scale before taking residues. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TracePole
open Matrix PrimeFiber PrimeLift Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 1400000

section
variable {K : Type} [CommRing K] {m : ℕ} {D Y : Mat m K}

def spectral (D Y : Mat m K) := Y * Dᵀ + J₀ m K * D * Yᵀ * J₀ m K

theorem spectral_action (a : Yᵀ * J₀ m K * Y = 0) :
    spectral D Y * Y = Y * Dᵀ * Y := by
  simp only [spectral,Matrix.add_mul]
  rw [Matrix.mul_assoc _ (J₀ m K) Y,Matrix.mul_assoc _ Yᵀ,← Matrix.mul_assoc Yᵀ,
      a,Matrix.mul_zero,add_zero]

theorem spectral_det (a : Yᵀ * J₀ m K * Y = 0) (z : K) :
    (1 - z • spectral D Y).det =
    (1 - z • (Y * Dᵀ)).det * (1 + z • (Y * Dᵀ)).det := by
  let B := Y * Dᵀ
  let E := J₀ m K * D * Yᵀ * J₀ m K
  have h : E * B = 0 := by
    have v := spectral_action (D:=D) a
    change (B + E) * Y = B * Y at v
    rw [Matrix.add_mul] at v
    have k : E * Y = 0 := add_left_cancel (v.trans (add_zero _).symm)
    rw [show B = Y * Dᵀ from rfl,← Matrix.mul_assoc,k,Matrix.zero_mul]
  have f : (1 - z • E) * (1 - z • B) = 1 - z • spectral D Y := by
    change _ = 1 - z • (B+E)
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.smul_mul,
      Matrix.mul_smul,h,smul_zero,smul_zero,sub_zero,smul_add,sub_add_eq_sub_sub]
  have e : (1 - z • E).det = (1 + z • B).det := by
    rw [show E = J₀ m K * (Bᵀ * J₀ m K) by
          simp only [B,E,transpose_mul,transpose_transpose,Matrix.mul_assoc],
        ← Matrix.mul_smul,det_one_sub_mul_comm,Matrix.smul_mul,Matrix.mul_assoc,jsq,
        Matrix.mul_neg,Matrix.mul_one,smul_neg,sub_neg_eq_add,← det_transpose,
        transpose_add,transpose_one,transpose_smul,transpose_transpose]
  rw [← f,det_mul,e,mul_comm]

theorem gram_cubic {t : K} (col : Yᵀ * J₀ m K * Y = (t*t) • J₀ m K)
    (bal : Y * Yᵀ + J₀ m K * (Y * Yᵀ) * J₀ m K = t • spectral D Y) :
    Y * Yᵀ * Y = t • (Y * Dᵀ * Y + (t*t) • (J₀ m K * D * J₀ m K)
      - t • (J₀ m K * Y * J₀ m K)) := by
  have s := congrArg (· * Y) bal
  simp only [spectral,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc] at s
  rw [← Matrix.mul_assoc Yᵀ,col] at s
  simp only [Matrix.mul_smul,smul_add] at s
  rw [smul_sub,smul_add,← mul_smul,eq_sub_iff_add_eq]
  simpa only [Matrix.mul_assoc,mul_smul] using s

end

section
variable {p m : ℕ} [Fact p.Prime]
variable {D Y : Mat m (O p)} {t : O p} {X : Mat m ℂ_[p]}

theorem normalized_cubic (h : Normalized D Y t X) :
    Y * Yᵀ * Y = t • (Y * Dᵀ * Y + (t*t) • (J₀ m (O p) * D * J₀ m (O p))
      - t • (J₀ m (O p) * Y * J₀ m (O p))) := by
  have c : critical ((inc p).mapMatrix D) X :=
    polynomial_system.mpr (Series.Gauge.Plane.Pole.Compress.split
      (isUnit_iff_ne_zero.mpr two_ne_zero) h.crit)
  apply gram_cubic (scaled c h.scale).1
  have e := (scaled (D:=Dᵀ) (Y:=Yᵀ) (t:=t) (Series.transpose_branch c)
    (by rw [map_tr,h.scale,transpose_smul])).2
  rw [transpose_sub,transpose_smul,transpose_transpose,transpose_transpose,
    transpose_mul,transpose_mul,transpose_transpose,jtr,neg_mul,neg_inj] at e
  have a := congrArg (J₀ m (O p) * ·) e
  rw [← Matrix.mul_assoc,jsq,neg_mul,Matrix.one_mul] at a
  simp only [transpose_sub,transpose_smul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.mul_smul] at a
  simp only [spectral,smul_add,Matrix.mul_assoc] at a ⊢
  linear_combination (norm := abel) a

theorem residual_cubic (h : Normalized D Y t X) :
    (red p).mapMatrix Y * ((red p).mapMatrix Y)ᵀ * (red p).mapMatrix Y = 0 := by
  have e := congrArg (red p).mapMatrix (normalized_cubic h)
  rw [map_mul,map_mul,map_tr,scale_map,h.small,zero_smul] at e
  exact e

end
#print axioms normalized_cubic
#print axioms residual_cubic

#print axioms spectral_det
#print axioms gram_cubic
end SP03.SymmetricCut.Place.TracePole
end
