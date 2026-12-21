module
public import SP03.FlowFreeNumber
public import SP03.FlowFreeBound

/-! Exact coordinate scales for the simultaneous inverse calculation. -/
@[expose] public section
noncomputable section
namespace SP03.FlowFree
open Matrix PrimeLift Triple.FourSplit.FlowOrbit
set_option maxHeartbeats 2500000

def loc (l : Entry 4) := pos l.1 l.2
theorem loc_lt (l : Entry 4) : loc l < 64 := by
  have h : ∀ i j, pos i j < 64 := by decide +kernel
  exact h _ _

theorem loc_iff (l : Entry 4) (i j : Ix) : loc l = pos i j ↔ i=l.1 ∧ j=l.2 := by
  have k (i : Ix) : idx i < 8 := by revert i; decide +kernel
  have z : ∀ i j : Ix, idx i = idx j → i = j := by decide +kernel
  constructor
  · unfold loc pos
    intro h
    have p := k j
    have q := k l.2
    exact ⟨z _ _ (by omega),z _ _ (by omega)⟩
  rintro ⟨rfl,rfl⟩
  rfl

def data (d : ℕ) (i : Ix) := ((2:ℂ)^144)⁻¹ * val (center d i i)
def approx (x : ℕ) : ComplexMat 4 := ((2:ℂ)^144)⁻¹ • (center x).map val

theorem approx_re (x : ℕ) (i j : Ix) :
    (approx x i j).re = ((raw x i j 0:ℝ)-2^154)/2^144 := by
  rw [approx,Matrix.smul_apply,smul_eq_mul,mul_comm,← div_eq_mul_inv]
  rw [div_eq_mul_inv,show ((2:ℂ)^144)⁻¹ = (((2:ℝ)^144)⁻¹:ℝ) by push_cast; rfl,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  norm_num [Matrix.map_apply,center,val,div_eq_mul_inv]

def code (u : Array ℕ) (l : Entry 4) (i j : Ix) : Gaussian :=
  ⟨read (loc l) (u[2*pos i j]?.getD 0),2^55,
   read (loc l) (u[2*pos i j+1]?.getD 0),2^55⟩

def table (u : Array ℕ) (l : Entry 4) : ComplexMat 4 := of fun i j => val (code u l i j)
def inverse (u : Array ℕ) (l : Entry 4) : ComplexMat 4 :=
  ((2:ℂ)^32)⁻¹ • table u l

theorem cap (l x : ℕ) : |(read l x:ℝ)-2^55| ≤ (2:ℝ)^55 := by
  have h : (read l x : ℝ)<2^56 := by exact_mod_cast read_le l x
  have g : (0:ℝ)≤read l x := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem inverse_bound (u : Array ℕ) (l : Entry 4) (i j : Ix) :
    ‖inverse u l i j‖ ≤ 2^26 := by
  rw [inverse,Matrix.smul_apply,smul_eq_mul,norm_mul,norm_inv,norm_pow,Complex.norm_ofNat]
  have h : ‖table u l i j‖ ≤ 2^55 + 2^55 := by
    apply val_bound (code u l i j) <;> simp only [code,Nat.cast_pow,Nat.cast_ofNat] <;> exact cap _ _
  exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ ((2:ℝ)^32)⁻¹)).trans (by norm_num)

theorem columns_at (u : Array ℕ) (l : Entry 4) (i j : Ix) :
    Represents (loc l) (columns u i j) (table u l i j) :=
  ⟨_,_,_,_,At.load _ _,At.repeatN _ _,At.load _ _,At.repeatN _ _,rfl⟩

theorem identity_at (l : Entry 4) (i j : Ix) : Represents (loc l) (identityCols i j)
    ((((2:ℂ)^176) • single l.1 l.2 (1:ℂ) : ComplexMat 4) i j) := by
  have h : pos i j < 64 := loc_lt (i,j)
  refine ⟨_,0,0,0,At.flag h (loc l) (2^176),At.zero _,At.zero _,At.zero _,?_⟩
  simp only [val,loc_iff,Matrix.smul_apply,Matrix.single_apply,smul_eq_mul]
  simp only [eq_comm (a:=l.1) (b:=i),eq_comm (a:=l.2) (b:=j)]
  split <;> norm_num

theorem d_scaled (d : ℕ) : (datumC d).map val = (2:ℂ)^144 • diagonal (data d) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [datumC,data]
  simp [datumC,h,val_zero]

theorem x_scaled (x : ℕ) : (center x).map val = (2:ℂ)^144 • approx x := by
  rw [approx,smul_smul,mul_inv_cancel₀ (by norm_num),one_smul]

theorem y_scaled (u : Array ℕ) (l : Entry 4) : table u l = (2:ℂ)^32 • inverse u l := by
  rw [inverse,smul_smul,mul_inv_cancel₀ (by norm_num),one_smul]

theorem residual_scale (D X : ComplexMat 4) :
    eqs ((2:ℂ)^144 • D) ((2:ℂ)^144 • X) + (1-(2:ℂ)^288) • std 4 ℂ =
      (2:ℂ)^288 • eqs D X := by
  simp only [eqs,std,← smul_sub]
  simp only [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← pow_add,show 144+144=288 by decide]
  simp only [smul_add,smul_sub,sub_smul,one_smul]
  abel

theorem derivative_scale (D X H : ComplexMat 4) :
    PrimeLift.slope ((2:ℂ)^144 • D) ((2:ℂ)^144 • X) ((2:ℂ)^32 • H) =
      (2:ℂ)^176 • PrimeLift.slope D X H := by
  simp only [PrimeLift.slope,← smul_sub]
  simp only [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← pow_add,show 144+32=176 by decide]
  simp only [transpose_sub,transpose_smul,smul_add,smul_sub]

end SP03.FlowFree
end
