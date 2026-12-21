module
public import SP03.JetFrameLyapNorm

/-! The diagonal change of metric transports the two isotropic columns to the prescribed eigenconic. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2500000

open AlgBridge
variable {d : Idx 4 → ℂ} {x y z : ℂ} {n : Tall}

def normalizeDelta (d : Idx 4 → ℂ) : Four := invB d * undoMat d

theorem delta_invB (a : AlgebraicIndependent ℚ d) :
    invB d * delta d * invB d = diagonal (mass d) := by
  rw [delta,bD,aD,invB,Matrix.mul_sub,Matrix.sub_mul]
  simp only [diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j
    have t : minus d i ≠ 0 := (Gauge.Plane.distinct_data a).1 _
    simp only [Matrix.sub_apply,diagonal_apply_eq,mass,ratio]
    field_simp
  simp [h]

theorem normalize_delta (a : AlgebraicIndependent ℚ d) :
    (normalizeDelta d)ᵀ * delta d * normalizeDelta d = 1 := by
  have i : (invB d)ᵀ=invB d := diagonal_transpose _
  have k : (undoMat d)ᵀ=undoMat d := diagonal_transpose _
  rw [normalizeDelta,transpose_mul,i,k,Matrix.mul_assoc _ _ (delta d),Matrix.mul_assoc,
    ← Matrix.mul_assoc (invB d * delta d),delta_invB a,← scale_mul d,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,undo_scale a,Matrix.one_mul,scale_undo a]

theorem normalized_pair (a : AlgebraicIndependent ℚ d) (u v : Tall) :
    (normalizeDelta d*u)ᵀ * delta d * (normalizeDelta d*v) = uᵀ*v := by
  rw [transpose_mul,Matrix.mul_assoc _ _ (delta d),Matrix.mul_assoc,
    ← Matrix.mul_assoc ((normalizeDelta d)ᵀ * delta d),normalize_delta a,Matrix.one_mul]

theorem blade_frame (a : AlgebraicIndependent ℚ d) (h : x≠0) (c : x^2+y^2+z^2=0) :
    ∃ n v : Tall, nᵀ * delta d * n=0 ∧ nᵀ * delta d * v=1 ∧ vᵀ * delta d * v=0 ∧
      n*k*nᵀ=invB d * pull d (blade 1 x y z) * invB d := by
  refine ⟨normalizeDelta d*normalN x y z,normalizeDelta d*normalV x y z,?_,?_,?_,?_⟩
  · rw [normalized_pair a,normal_null h c]
  · rw [normalized_pair a,normal_unit h c]
  · rw [normalized_pair a,normal_dual h c]
  have i : (invB d)ᵀ=invB d := diagonal_transpose _
  have t : (undoMat d)ᵀ=undoMat d := diagonal_transpose _
  rw [normalizeDelta,transpose_mul,transpose_mul,i,t,pull,← normal_blade h c]
  simp only [Matrix.mul_assoc]

theorem blade_lead (a : AlgebraicIndependent ℚ d)
    (b : n*k*nᵀ=invB d * pull d (blade 1 x y z) * invB d) :
    (fromRows n (Complex.I • n)) * k * (fromRows (bD d*n) (Complex.I • (aD d*n)))ᵀ =
      family d Complex.I 1 x y z := by
  let U := fromRows (1 : Four) (Complex.I • (1 : Four))
  let W := fromCols (bD d) (Complex.I • aD d)
  have e : U*n = fromRows n (Complex.I • n) := by
    rw [show U=fromRows (1 : Four) (Complex.I • (1 : Four)) from rfl,fromRows_mul,
      Matrix.smul_mul,Matrix.one_mul]
  have r : nᵀ * W = (fromRows (bD d*n) (Complex.I • (aD d*n)))ᵀ := by
    simp only [W,transpose_fromRows,transpose_smul,transpose_mul,bD,aD,diagonal_transpose,
      mul_fromCols,Matrix.mul_smul]
  have v : U*invB d = AlgBridge.L d Complex.I := by
    simp only [U,AlgBridge.L,fromRows_mul,Matrix.smul_mul,Matrix.one_mul]
  have m : invB d * bD d = 1 := by
    have z (i) : minus d i ≠ 0 := (Gauge.Plane.distinct_data a).1 _
    simp [invB,bD,diagonal_mul_diagonal,z]
  have j : invB d * aD d = diagonal (ratio d) := by
    rw [invB,aD,diagonal_mul_diagonal]
    congr 1
    funext i
    rw [ratio,div_eq_mul_inv,mul_comm]
  have w : invB d * W = AlgBridge.R d Complex.I := by
    simp only [W,AlgBridge.R,mul_fromCols,Matrix.mul_smul,m,j]
  rw [← e,← r,Matrix.mul_assoc U n k,Matrix.mul_assoc U,← Matrix.mul_assoc (n*k),b,
    family,AlgBridge.lift,← v,← w]
  simp only [Matrix.mul_assoc]

#print axioms blade_frame
#print axioms blade_lead

end SP03.Series.JetFrame
end
