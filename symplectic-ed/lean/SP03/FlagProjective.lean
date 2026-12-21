module
public import SP03.FlagRadial

/-! Projective critical directions have a unique normalized representative off the two divisors. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

def moving (U Z : ComplexMat m) :=
  pairing U Z≠0 ∧ pairing Z Z≠0 ∧ Zᵀ * std m ℂ * Z=0 ∧ Z * std m ℂ * Zᵀ=0 ∧
  ∀ H, lie H → logNumerator U Z (Z*H)=0 ∧ logNumerator U Z (Zᵀ*H)ᵀ=0

theorem swap_trans (W Y : ComplexMat m) :
    pairing Wᵀ Y=pairing W Yᵀ := by
  simp only [pairing,← Matrix.trace_transpose (Wᵀ * Yᵀ),transpose_mul,transpose_transpose]
  exact trace_mul_comm _ _

theorem central_moves (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z)
    (z : Z≠0) : moving U Z := by
  have q := non_null a c z
  refine ⟨(radial c).symm ▸ q,q,c.1.1,by simpa only [transpose_transpose] using c.2.1,?_⟩
  intro H h
  rw [at_center c a z,at_center c a z,← swap_trans,transpose_sub]
  exact ⟨c.1.2 _ h,c.2.2 _ h⟩

theorem moving.normalized (v : moving U Z) : central U (normalize U Z) := by
  rcases v with ⟨_,q,l,r,d⟩
  let t := pairing U Z / pairing Z Z
  have k : normalize U Z=t • Z := rfl
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simp only [k,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,l,smul_zero]
  · intro H h
    have e := (normalized_test q (Z*H)).mp (d H h).1
    rw [k] at e ⊢
    rw [Matrix.smul_mul,pairing,Matrix.mul_smul,trace_smul,show ((U-t • Z)ᵀ*(Z*H)).trace=0 from e,smul_zero]
  · simp only [k,transpose_smul,transpose_transpose,Matrix.smul_mul,Matrix.mul_smul,r,smul_zero]
  · intro H h
    have e := (normalized_test q (Zᵀ*H)ᵀ).mp (d H h).2
    rw [← transpose_sub,swap_trans]
    rw [k] at e ⊢
    rw [transpose_smul,Matrix.smul_mul,transpose_smul,pairing,Matrix.mul_smul,
      trace_smul,show ((U-t • Z)ᵀ*(Zᵀ*H)ᵀ).trace=0 from e,smul_zero]

theorem moving.unique (v : moving U Z) {t : ℂ} (ht : t≠0) (c : central U (t • Z)) :
    t • Z=normalize U Z := by
  have b := radial c
  unfold pairing at b
  rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,trace_smul,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_right_inj' ht] at b
  have e : t=pairing U Z / pairing Z Z :=
    (eq_div_iff v.2.1).mpr b.symm
  rw [e];rfl

theorem cross_blocks (c : central U Z) {L R : Rect m n ℂ} {d}
    (v : Adapted U Z L R d) :
    Lᵀ*(U-Z)*Zᵀ=0 ∧ Zᵀ*(U-Z)*R=0 := by
  have t : Lᵀ * std m ℂ * Z=0 := by
    have e := congrArg Matrix.transpose v.left
    simpa only [transpose_mul,transpose_transpose,std_transpose,Matrix.neg_mul,Matrix.mul_neg,
      ← Matrix.mul_assoc,transpose_zero,neg_eq_zero] using e
  have s := central_normal c
  have l := s.left
  have r := s.right
  rw [sharp_flip,neg_mul,flipJ] at l
  rw [sharp_flip,mul_neg,flipJ] at r
  constructor
  · rw [Matrix.mul_assoc,← neg_eq_zero,← Matrix.mul_neg,r]
    simp only [← Matrix.mul_assoc,t,Matrix.zero_mul]
  · rw [← neg_eq_zero,← Matrix.neg_mul,l]
    simp only [Matrix.mul_assoc,v.right,
      Matrix.mul_zero]

end SP03.Series.Flags
end
