module
public import SP03.SeriesVertex

/-! Two-by-two Lyapunov correction. Both the forward and inverse polynomial
identities hold before division, in every commutative ring. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix
set_option maxHeartbeats 2500000

abbrev Block (K : Type) := Matrix (Fin 2) (Fin 2) K

section Ring
variable {R : Type} [CommRing R]

/-- Coefficient matrix on the three symmetric entries. -/
def symSystem (M : Block R) : Matrix (Fin 3) (Fin 3) R :=
  !![M 0 0,M 1 0,0; M 0 1,M.trace,M 1 0; 0,M 0 1,M 1 1]

theorem symSystem_det (M : Block R) : (symSystem M).det = M.det * M.trace := by
  simp [symSystem,det_fin_three,det_fin_two,trace_fin_two]
  ring

/-- The adjugate applied to minus the two diagonal entries and the off-diagonal sum. -/
def lyapNum (M B : Block R) : Block R :=
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  let u := B 0 0
  let v := B 0 1 + B 1 0
  let w := B 1 1
  let x := c*d*v - ((a+d)*d-b*c)*u - c*c*w
  let y := b*d*u + a*c*w - a*d*v
  let z := a*b*v - b*b*u - (a*(a+d)-b*c)*w
  !![x,y;y,z]

theorem lyapNum_sym (M B : Block R) : (lyapNum M B)ᵀ = lyapNum M B := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem lyapNum_skew (M B : Block R) :
    ((M.det * M.trace) • B + lyapNum M B * M)ᵀ =
      -((M.det * M.trace) • B + lyapNum M B * M) := by
  ext i j
  simp only [Matrix.transpose_apply,Matrix.neg_apply,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [lyapNum,det_fin_two,trace_fin_two] <;> ring

theorem lyapNum_shift (M B L : Block R) (h : Lᵀ=L) :
    lyapNum M (B+L*M) = lyapNum M B - (M.det*M.trace) • L := by
  have k : L 1 0=L 0 1 := congrArg (fun X => X 0 1) h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lyapNum,det_fin_two,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,k] <;> ring

end Ring

section Field
variable {K : Type} [Field K]

def lyapLeft (M B : Block K) : Block K := (M.det*M.trace)⁻¹ • lyapNum M B
def lyapRight (M B : Block K) : Block K := lyapLeft Mᵀ Bᵀ

theorem lyapLeft_sym (M B : Block K) : (lyapLeft M B)ᵀ=lyapLeft M B := by
  rw [lyapLeft,transpose_smul,lyapNum_sym]

theorem lyapLeft_skew (M B : Block K) (hd : M.det ≠ 0) (ht : M.trace ≠ 0) :
    (B+lyapLeft M B*M)ᵀ= -(B+lyapLeft M B*M) := by
  have a := congrArg (fun X : Block K => (M.det*M.trace)⁻¹ • X) (lyapNum_skew M B)
  rw [lyapLeft,Matrix.smul_mul]
  simpa only [← transpose_smul,smul_add,inv_smul_smul₀ (mul_ne_zero hd ht),smul_neg] using a

theorem lyapRight_sym (M B : Block K) : (lyapRight M B)ᵀ=lyapRight M B := lyapLeft_sym _ _

theorem lyapRight_skew (M B : Block K) (hd : M.det ≠ 0) (ht : M.trace ≠ 0) :
    (B+M*lyapRight M B)ᵀ= -(B+M*lyapRight M B) := by
  have a := lyapLeft_skew Mᵀ Bᵀ (by simpa using hd) (by simpa using ht)
  change (Bᵀ+lyapRight M B*Mᵀ)ᵀ= -(Bᵀ+lyapRight M B*Mᵀ) at a
  rw [transpose_add,transpose_mul,transpose_transpose,transpose_transpose,lyapRight_sym] at a
  rw [transpose_add,transpose_mul,lyapRight_sym,a,neg_neg]

variable [CharZero K]

theorem lyapNum_zero (M B : Block K) (e : Bᵀ= -B) : lyapNum M B = 0 := by
  have k (i j) : B j i= -B i j := congrArg (fun X => X i j) e
  have d (i) : B i i=0 := add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp (k i i))
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lyapNum,d,k 0 1]

theorem lyapLeft_unique (M B L : Block K) (hd : M.det ≠ 0) (ht : M.trace ≠ 0)
    (h : Lᵀ=L) (k : (B+L*M)ᵀ= -(B+L*M)) : L=lyapLeft M B := by
  have a := lyapNum_zero M _ k
  rw [lyapNum_shift M B L h,sub_eq_zero] at a
  rw [lyapLeft,a,inv_smul_smul₀ (mul_ne_zero hd ht)]

theorem lyapRight_unique (M B L : Block K) (hd : M.det ≠ 0) (ht : M.trace ≠ 0)
    (h : Lᵀ=L) (k : (B+M*L)ᵀ= -(B+M*L)) : L=lyapRight M B := by
  apply lyapLeft_unique Mᵀ Bᵀ L (by simpa using hd) (by simpa using ht) h
  rw [transpose_add,transpose_mul,h] at k
  rw [k,transpose_neg,transpose_add,transpose_mul,h,k,neg_neg]

theorem solveLeft (M B : Block K) (hd : M.det ≠ 0) (ht : M.trace ≠ 0) :
    ∃! L : Block K, Lᵀ=L ∧ (B+L*M)ᵀ= -(B+L*M) :=
  ⟨lyapLeft M B,⟨lyapLeft_sym _ _,lyapLeft_skew _ _ hd ht⟩,
    fun L a => lyapLeft_unique M B L hd ht a.1 a.2⟩

theorem solveRight (M B : Block K) (hd : M.det ≠ 0) (ht : M.trace ≠ 0) :
    ∃! L : Block K, Lᵀ=L ∧ (B+M*L)ᵀ= -(B+M*L) :=
  ⟨lyapRight M B,⟨lyapRight_sym _ _,lyapRight_skew _ _ hd ht⟩,
    fun L a => lyapRight_unique M B L hd ht a.1 a.2⟩

end Field

end SP03.Series.Jet
end
