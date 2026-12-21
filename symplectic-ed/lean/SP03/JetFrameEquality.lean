module
public import SP03.JetFrameCross

/-! Exact agreement of the adapted matrix and the radical-free formula. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix DiagPole
set_option maxHeartbeats 3400000
variable {d : Idx 4 → ℂ} {U V : Tall} {S : B ℂ}

theorem coords_first (L R : Cols) (D : ComplexMat 4) (i : Fin 4) :
    coords L R D 0 i = -((L 3)ᵀ * (std 4 ℂ * (D * R i))) := by
  simp [coords,Matrix.mul_apply,Fin.sum_univ_four,JetFrame.j,gram,pieces]

theorem coords_second (L R : Cols) (D : ComplexMat 4) (i : Fin 4) :
    coords L R D 1 i = -((L 2)ᵀ * (std 4 ℂ * (D * R i))) := by
  simp [coords,Matrix.mul_apply,Fin.sum_univ_four,JetFrame.j,gram,pieces]

theorem trans_P (d : Idx 4 → ℂ) (U V : Tall) :
    (Uᵀ*(aD d*bD d)*V)ᵀ=Vᵀ*(aD d*bD d)*U := by
  rw [product_eq,transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

theorem trans_A (d : Idx 4 → ℂ) (U V : Tall) :
    (Uᵀ*(aD d*aD d+bD d*bD d)*V)ᵀ=Vᵀ*(aD d*aD d+bD d*bD d)*U := by
  rw [sum_eq,transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

theorem reduced_eq (a : AlgebraicIndependent ℚ d)
    (u : Dual (aD d) (bD d) (normalizeDelta d*U) (normalizeDelta d*V))
    (f : S*Fmat (aD d) (bD d) (normalizeDelta d*U) = 1) :
    coords (adapted (aD d) (bD d) (normalizeDelta d*U) (normalizeDelta d*V) S)
      (right (aD d) (bD d) (normalizeDelta d*U) (normalizeDelta d*V)) (double (aD d) (bD d)) =
      reduced e (aD d*bD d) (aD d*aD d+bD d*bD d) U V S := by
  have sh := u.shape f
  obtain ⟨l,k,m⟩ := low_blocks u S
  have y : Fmat (aD d) (bD d) (normalizeDelta d*U)=Uᵀ*(aD d*bD d)*U := cross_P a U U
  have w : (normalizeDelta d*U)ᵀ * (bD d*bD d-aD d*aD d) *
    (aD d*bD d*(normalizeDelta d*V)) = Uᵀ*(aD d*bD d)*V := cross_P a U V
  ext i j : 1
  fin_cases i <;> fin_cases j
  · exact sh.col 0
  · erw [coords_first]
    simp [adapted,left,right,reduced,top_w,cross_P a,cross_A a,trans_P,trans_A,-transpose_mul]
  · erw [coords_first]
    simp [adapted,left,right,reduced,top_r u,cross_P a,trans_P,-transpose_mul]
  · erw [coords_first]
    simp [adapted,left,right,reduced,top_w,cross_P a,cross_A a,trans_P,-transpose_mul]
  · exact sh.col 1
  · erw [coords_second]
    simp [adapted,left,right,reduced,next_w,cross_A a]
  · erw [coords_second]
    simp [adapted,left,right,reduced,next_r u,cross_P a]
  · erw [coords_second]
    simp [adapted,left,right,reduced,next_w,cross_A a]
  · exact sh.col 2
  · erw [l,y]
    rfl
  · exact k
  · erw [m,w]
    rfl
  · exact sh.row 0
  · exact sh.row 1
  · exact sh.row 2
  · exact sh.row 3

#print axioms reduced_eq

end SP03.Series.JetFrame
end
