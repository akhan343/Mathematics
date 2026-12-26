module
public import SP03.SymAdaptFrame

/-! Compression of the cubic and the two commutators to the frame. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.Adapt
open Matrix
set_option maxHeartbeats 700000
variable {R K i r : Type} [CommRing R] [Field K] [Fintype i] [DecidableEq i]
  [Fintype r] [DecidableEq r] {ρ : R →+* K} {Z P Q J : Matrix i i R} {t : R}
  {H E : Matrix r i R} {D : Matrix i i K}

def gram (X : Matrix i r R) := Xᵀ * X

omit [DecidableEq i] [Fintype r] [DecidableEq r] in
theorem gram_sym (X : Matrix i r R) : (gram X)ᵀ = gram X := by
  simp only [gram,transpose_mul,transpose_transpose]

omit [DecidableEq i] [DecidableEq r] in
theorem product (small : ρ t = 0) (f : ∃ W, Z - (Z * Eᵀ) * (H * Z) = (t*t) • W)
    (cubic : ∃ G, Z * Zᵀ * Z = t • G ∧ (G.map ρ) = Z.map ρ * Dᵀ * Z.map ρ) :
    let L := Z * Eᵀ
    let N := Zᵀ * Hᵀ
    ∃ T, gram N * gram L = t • T ∧ T.map ρ = (N.map ρ)ᵀ * Dᵀ * L.map ρ := by
  obtain ⟨W,w⟩ := f
  obtain ⟨G,g,b⟩ := cubic
  have u := congrArg Matrix.transpose w
  rw [transpose_sub,transpose_mul,transpose_mul,transpose_smul] at u
  have v : Zᵀ - (t*t) • Wᵀ = Zᵀ * Hᵀ * (Z * Eᵀ)ᵀ := by rw [← u,sub_sub_cancel]
  refine ⟨H * G * Eᵀ - t • (H * Z * Wᵀ * (Z * Eᵀ)), ?_, ?_⟩
  · dsimp only [gram]
    calc
      _ = H * Z * ((Zᵀ * Hᵀ) * (Z * Eᵀ)ᵀ) * (Z * Eᵀ) := by
        simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc]
      _ = _ := by
        rw [← v,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,smul_sub,
          ← mul_smul,Matrix.mul_assoc H Z Zᵀ,← Matrix.mul_assoc _ Z Eᵀ,
          Matrix.mul_assoc H,g,Matrix.mul_smul,Matrix.smul_mul]
  · simp only [map_diff,Matrix.map_mul,map_scale,small,zero_smul,sub_zero,b,
      Matrix.transpose_map,transpose_mul,transpose_transpose,Matrix.mul_assoc]

omit [DecidableEq i] [DecidableEq r] in
theorem commutator (small : ρ t = 0) {G : Matrix i i R} (jt : Jᵀ = -J) (f : ∃ W, Z - (Z * Eᵀ) * (H * Z) = (t*t) • W)
    (g : J * (Z * Zᵀ) - Z * Zᵀ * J = t • G) :
    let U := H * J * (Z * Eᵀ)
    let B := gram (Zᵀ * Hᵀ)
    ∃ F, U * B + B * Uᵀ = t • F ∧ F.map ρ = (H * G * Hᵀ).map ρ := by
  obtain ⟨W,w⟩ := f
  let V := H * J * (Z * Eᵀ)
  let M := Zᵀ * Hᵀ
  let S := H * J * W
  have a : V * Mᵀ = H * J * Z - (t*t) • S := by
    unfold V M S
    rw [transpose_mul,transpose_transpose,transpose_transpose,Matrix.mul_assoc,
      ← Matrix.mul_smul,← Matrix.mul_sub,← w,sub_sub_cancel]
  have b : V * gram M = H * J * (Z * Zᵀ) * Hᵀ - (t*t) • (S * M) := by
    rw [gram,← Matrix.mul_assoc,a,Matrix.sub_mul,Matrix.smul_mul]
    simp only [M, Matrix.mul_assoc]
  have d : V * gram M + gram M * Vᵀ = t • (H * G * Hᵀ - t • (S * M + (S*M)ᵀ)) := by
    rw [← gram_sym M,← transpose_mul,gram_sym,b,transpose_sub,transpose_smul,
      transpose_mul,transpose_mul,transpose_mul,transpose_mul,transpose_transpose,
      transpose_transpose,jt]
    have h := congrArg (fun X => H * X * Hᵀ) g
    simp only [Matrix.mul_sub, Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_assoc] at h
    simp only [Matrix.mul_neg,Matrix.neg_mul,smul_sub,smul_add,← mul_smul,Matrix.mul_assoc]
    rw [← h]
    abel
  exact ⟨_,d,by rw [map_diff,map_scale,small,zero_smul,sub_zero]⟩

end SP03.SymmetricCut.Place.Adapt
end
