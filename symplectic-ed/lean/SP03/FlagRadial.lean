module
public import SP03.FlagTransverse
public import SP03.CentreField

/-! The normalized derivative of q/ℓ² and its unique affine critical representative. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

theorem exists_adapted (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z) :
    ∃ L R : Rect m (m-Z.rank) ℂ, ∃ d, Adapted U Z L R d := by
  obtain ⟨K,E,G,t,h,g⟩ := fixed_frames a c
  exact adapt t.adj.cut t.cut g h (split_at (smaller_independent a c t.cut t.adj.cut g h))

theorem vanish (c : central U Z) : Z*(U-Z)ᵀ*Z=0 := by
  have v := side_skew c.1
  rw [skew,transpose_mul,transpose_mul,transpose_transpose,std_transpose,neg_mul,neg_inj] at v
  have e := congrArg (Z * ·) v
  have w : Z*std m ℂ*Zᵀ=0 := by simpa only [transpose_transpose] using c.2.1
  simp only [← Matrix.mul_assoc,w,zero_mul] at e
  have j := congrArg (· * std m ℂ) e
  simpa only [Matrix.mul_assoc,std_square,mul_neg,mul_one,zero_mul,eq_comm,neg_eq_zero] using j

theorem radial (c : central U Z) : pairing U Z=pairing Z Z := by
  obtain ⟨D,h⟩ := inner_inverse Z
  have t : pairing (U-Z) Z=0 := by
    unfold pairing
    conv => lhs; arg 1; rhs; rw [← h]
    rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,vanish c,zero_mul,trace_zero]
  rwa [pairing,transpose_sub,Matrix.sub_mul,trace_sub,sub_eq_zero] at t

theorem non_null (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z) (z : Z ≠ 0) :
    pairing Z Z ≠ 0 := by
  intro h
  apply z
  have e : central U 0 := by simp [central,side,pairing]
  have b := (radial c).trans h
  have d := (pairing_swap Z U).trans b
  apply centre_value_injective a c e
  unfold value pairing at *
  simp only [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub,b,d,h,transpose_zero,
    zero_mul,mul_zero,trace_zero]
  abel

/-- The numerator of the derivative of q/ℓ² after removing a factor of two. -/
def logNumerator (U Z W : ComplexMat m) :=
  pairing U Z * pairing Z W - pairing Z Z * pairing U W

def normalize (U Z : ComplexMat m) := (pairing U Z / pairing Z Z) • Z

theorem normalized_test (g : pairing Z Z≠0) (W : ComplexMat m) :
    logNumerator U Z W=0 ↔ pairing (U-normalize U Z) W=0 := by
  rw [logNumerator,normalize]
  conv => rhs; lhs; unfold pairing
  rw [transpose_sub,transpose_smul,Matrix.sub_mul,
    Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul,sub_eq_zero,sub_eq_zero]
  change _ ↔ pairing U W=pairing U Z / pairing Z Z * pairing Z W
  rw [div_mul_eq_mul_div, eq_div_iff g, mul_comm (pairing U W),eq_comm]

theorem at_center (c : central U Z) (a : AlgebraicIndependent ℚ (flat U))
    (z : Z≠0) (W : ComplexMat m) :
    logNumerator U Z W=0 ↔ pairing (U-Z) W=0 := by
  have h := non_null a c z
  rw [normalized_test h,normalize,radial c,div_self h,one_smul]

end SP03.Series.Flags
end
