module
public import SP03.Radial
public import SP03.OnePoint

/-! Ordinary-transpose transport to a split basis.
The change of basis is left unnormalized to keep coefficients in ℚ(i). -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

abbrev Sq (m : ℕ) := Half m ℂ
def Q (m : ℕ) : ComplexMat m := fromBlocks 0 1 1 0
def D (m : ℕ) := signH m ℂ
def rot (m : ℕ) (z : ℂ) : ComplexMat m := 1 + z • Q m
def P (m : ℕ) := rot m Complex.I
def N (m : ℕ) := (2:ℂ)⁻¹ • rot m (-Complex.I)
def split (U : ComplexMat m) := N m * U * P m
def original (U : ComplexMat m) := P m * U * N m

theorem Qt : (Q m)ᵀ=Q m := by simp [Q,fromBlocks_transpose]
theorem Dt : (D m)ᵀ=D m := by simp [D,signH,halves,fromBlocks_transpose]
theorem QQ : Q m * Q m=1 := by
  simp [Q,fromBlocks_multiply,fromBlocks_one]
theorem JQ : std m ℂ * Q m=D m := by
  simp [Q,D,signH,halves,std_blocks,fromBlocks_multiply]
theorem QJ : Q m * std m ℂ= -D m := by
  have e := congrArg Matrix.transpose (JQ (m:=m))
  rwa [transpose_mul,Qt,Dt,std_transpose,mul_neg,neg_eq_iff_eq_neg] at e
theorem DQ : D m*Q m=std m ℂ := by rw [← JQ,Matrix.mul_assoc,QQ,mul_one]
theorem Pt : (P m)ᵀ=P m := by simp [P,rot,Qt]
theorem Nt : (N m)ᵀ=N m := by simp [N,rot,Qt]
theorem PN : P m * N m=1 := by
  rw [P,N,rot,rot,Matrix.mul_smul,neg_smul,← sub_eq_add_neg,
    Matrix.add_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_smul,QQ,smul_smul,Complex.I_mul_I,neg_one_smul]
  rw [show (1:ComplexMat m)-Complex.I • Q m+(Complex.I • Q m - -1) = (2:ℂ) • (1:ComplexMat m)
      by rw [two_smul]; abel,smul_smul,inv_mul_cancel₀ (by norm_num),one_smul]
theorem NP : N m * P m=1 := mul_eq_one_comm.mp PN

theorem PP : P m * P m = (2*Complex.I) • Q m := by
  rw [P,rot,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_smul,QQ,smul_smul,Complex.I_mul_I,neg_one_smul,mul_smul,two_smul]
  abel

theorem PJP : P m * std m ℂ * P m = (2:ℂ) • std m ℂ := by
  have h : P m * std m ℂ = (2:ℂ) • (std m ℂ * N m) := by
    rw [P,N,rot,rot,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,QJ,smul_neg,
      Matrix.mul_smul,smul_smul,mul_inv_cancel₀ (by norm_num),one_smul,Matrix.mul_add,
      Matrix.mul_one,Matrix.mul_smul,JQ,neg_smul]
  rw [h,Matrix.smul_mul,Matrix.mul_assoc,NP,mul_one]

theorem NJP : N m * std m ℂ * P m = Complex.I • D m := by
  have e : std m ℂ * P m = P m * (Complex.I • D m) := by
    have qd : Q m * D m = -std m ℂ := by
      simpa only [transpose_mul,Qt,Dt,std_transpose] using congrArg Matrix.transpose (DQ (m:=m))
    rw [P,rot,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,JQ,
      Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_smul,qd,smul_smul,
      Complex.I_mul_I,neg_one_smul,neg_neg,add_comm]
  rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,NP,one_mul]

theorem split_original (U : ComplexMat m) : split (original U)=U := by
  rw [split,original,← Matrix.mul_assoc,← Matrix.mul_assoc,NP,one_mul,Matrix.mul_assoc,NP,mul_one]
theorem original_split (U : ComplexMat m) : original (split U)=U := by
  rw [original,split,← Matrix.mul_assoc,← Matrix.mul_assoc,PN,one_mul,Matrix.mul_assoc,PN,mul_one]

theorem congr_rot {X Y : ComplexMat m} : P m * X * P m=P m * Y * P m ↔ X=Y := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  simpa only [← Matrix.mul_assoc,NP,Matrix.one_mul,Matrix.mul_assoc X,Matrix.mul_assoc Y,PN,
    Matrix.mul_one] using congrArg (fun M => N m*M*N m) h

def test (W X : ComplexMat m) := Wᵀ*Q m*X*D m
def Critical (U X : ComplexMat m) := Sp X ∧ skew (test (U-X) X)


theorem rot_t (U : ComplexMat m) : P m * (original U)ᵀ=Uᵀ * P m := by
  simp only [original,transpose_mul,Nt,Pt,← Matrix.mul_assoc,PN,Matrix.one_mul]

theorem rot_sp (X : ComplexMat m) : Sp (original X) ↔ Sp X := by
  unfold Sp
  rw [← congr_rot,← Matrix.mul_assoc,← Matrix.mul_assoc,rot_t,
    Matrix.mul_assoc _ (original X),original,Matrix.mul_assoc _ (N m),NP,
    Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_assoc _ (std m ℂ),Matrix.mul_assoc Xᵀ,
    ← Matrix.mul_assoc (P m),PJP,Matrix.mul_smul,Matrix.smul_mul]
  exact (smul_right_injective _ (by norm_num : (2:ℂ)≠0)).eq_iff

theorem rot_test (U X : ComplexMat m) :
    P m * residual (original U) (original X) * P m = (-2:ℂ) • test (U-X) X := by
  have t : original U-original X=original (U-X) := by
    rw [original,original,original,Matrix.mul_sub,Matrix.sub_mul]
  rw [residual,t,← Matrix.mul_assoc,← Matrix.mul_assoc,rot_t,original,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (U-X)ᵀ,PP,
    Matrix.mul_assoc _ (N m),Matrix.mul_assoc _ (N m * _),NJP,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,smul_smul,
    mul_comm Complex.I, mul_assoc,Complex.I_mul_I,mul_neg_one,test]

theorem transport (U X : ComplexMat m) : critical (original U) (original X) ↔ Critical U X := by
  rw [polynomial_system,Critical,rot_sp,skew,← congr_rot,mul_neg,neg_mul,rot_test,
    show ∀ R : ComplexMat m, P m * Rᵀ * P m = (P m * R * P m)ᵀ from
      fun R => by rw [transpose_mul,transpose_mul,Pt,Matrix.mul_assoc],
    rot_test,transpose_smul,← smul_neg, (smul_right_injective _ (by norm_num : (-2:ℂ)≠0)).eq_iff]
  rfl

theorem split_critical (U X : ComplexMat m) : Critical (split U) (split X) ↔ critical U X := by
  rw [← transport,original_split,original_split]

def normalizer (a : Sq m) := halves a⁻¹ aᵀ
def unitData (b c d : Sq m) : ComplexMat m := fromBlocks 1 b c d
variable {a : Sq m}

theorem normal_sp (h : IsUnit a.det) : Sp (normalizer a) := by
  have e := congrArg Matrix.transpose (mul_nonsing_inv a h)
  rw [transpose_mul,transpose_one] at e
  simp [Sp,normalizer,halves,std_blocks,fromBlocks_transpose,fromBlocks_multiply,
    mul_nonsing_inv _ h,e]

theorem normal_metric (h : IsUnit a.det) :
    (normalizer a)ᵀ * Q m * normalizer a=Q m := by
  have e := congrArg Matrix.transpose (mul_nonsing_inv a h)
  rw [transpose_mul,transpose_one] at e
  simp [normalizer,halves,Q,fromBlocks_transpose,fromBlocks_multiply,mul_nonsing_inv _ h,e]

theorem normalize (h : IsUnit a.det) (U X : ComplexMat m) :
    Critical (normalizer a * U) (normalizer a * X) ↔ Critical U X := by
  have t : ∀ L : ComplexMat m, (normalizer a)ᵀ * L * normalizer a = L →
      ∀ W : ComplexMat m, (normalizer a * W)ᵀ * L * (normalizer a * X)=Wᵀ*L*X :=
    fun L hl W => by rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Wᵀ,
      Matrix.mul_assoc Wᵀ,hl]
  rw [Critical,Critical,Sp,Sp,t _ (normal_sp h),← Matrix.mul_sub,test,test,
    t _ (normal_metric h)]

theorem normalize_data (h : IsUnit a.det) (b c d : Sq m) :
    normalizer a * fromBlocks a b c d=unitData (a⁻¹*b) (aᵀ*c) (aᵀ*d) := by
  simp [normalizer,halves,unitData,fromBlocks_multiply,nonsing_inv_mul _ h]

end SP03.Stein
