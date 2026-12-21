module
public import SP03.GeoBridgeFrames

/-! Frames, core and the affine tensor map. The direction is parameterized redundantly by two Lie generators and one core increment. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags.Bridge
open Matrix Gauge
variable {m r : ℕ} {U Z W : ComplexMat m} {A B : Tall m r ℂ} {K : Sq r ℂ}

def action (x : Dir m r) (Z : ComplexMat m) :=
  x.1.val*Z + Z*x.2.1.valᵀ

def slot (C : Sq r ℂ) : Dir m r := (0,0,C)

def speed (A B : Tall m r ℂ) (K : Sq r ℂ) (x : Dir m r) :=
  action x (matrix A B K) + matrix A B x.2.2

theorem full_chart (a : LeftInv A) (b : LeftInv B) {P Q : Tall m r ℂ} (C : Sq r ℂ) :
    variation A P ∧ variation B Q ↔
      ∃ x : Dir m r, P=x.1.val*A ∧ Q=x.2.1.val*B ∧ C=x.2.2 := by
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨H,h⟩ := lift_frame a p
    obtain ⟨L,l⟩ := lift_frame b q
    exact ⟨(H,L,C),h.symm,l.symm,rfl⟩
  rintro ⟨x,rfl,rfl,_⟩
  exact ⟨acts x.1.property A,acts x.2.1.property B⟩

theorem speed_expand (x : Dir m r) :
    speed A B K x = matrix (x.1.val*A) B K + matrix A (x.2.1.val*B) K + matrix A B x.2.2 := by
  simp only [speed,action,matrix,transpose_mul,Matrix.mul_assoc]

theorem speed_slot (C : Sq r ℂ) : speed A B K (slot (m:=m) C)=matrix A B C := by
  simp [speed,action,slot]

theorem affine_test (X : ComplexMat m) (C : Sq r ℂ) :
    pairing X (matrix A B C) = ((Aᵀ*X*B)ᵀ * C).trace := by
  rw [pairing,matrix,transpose_mul,transpose_mul,transpose_transpose,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm _ Bᵀ,← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

theorem affine_zero (W : ComplexMat m) :
    (∀ C : Sq r ℂ, pairing W (matrix A B C)=0) ↔ Aᵀ*W*B=0 := by
  constructor
  · intro z
    ext i j
    have p := z (single i j 1)
    rw [affine_test,trace_mul_single,transpose_apply,MulOpposite.op_one,one_smul] at p
    exact p
  intro h C
  rw [affine_test,h,transpose_zero,Matrix.zero_mul,trace_zero]

theorem p_add (A B C : ComplexMat m) : pairing A (B+C)=pairing A B+pairing A C := by
  rw [pairing,pairing,pairing,Matrix.mul_add,trace_add]

theorem p_sub (A B C : ComplexMat m) : pairing A (B-C)=pairing A B-pairing A C := by
  rw [pairing,pairing,pairing,Matrix.mul_sub,trace_sub]

theorem p_smul (A B : ComplexMat m) (c : ℂ) : pairing A (c • B)=c * pairing A B := by
  rw [pairing,pairing,Matrix.mul_smul,trace_smul,smul_eq_mul]

theorem p_zero (A : ComplexMat m) : pairing A 0=0 := by
  rw [pairing,Matrix.mul_zero,trace_zero]

theorem p_left (A B C : ComplexMat m) : pairing (A-B) C=pairing A C-pairing B C := by
  rw [pairing_swap,p_sub,pairing_swap C,pairing_swap C]

theorem central_act (c : central U Z) (x : Dir m r) :
    pairing (U-Z) (action x Z)=0 := by
  have b := c.2.2 _ (transpose_lie x.1.property)
  rw [← transpose_sub,swap_trans,transpose_mul,transpose_transpose,transpose_transpose] at b
  rw [action,p_add,b,c.1.2 _ (transpose_lie x.2.1.property),zero_add]

structure Critical (U : ComplexMat m) (A B : Tall m r ℂ) (K : Sq r ℂ) : Prop where
  left : LeftInv A
  right : LeftInv B
  leftIso : Aᵀ*std m ℂ*A=0
  rightIso : Bᵀ*std m ℂ*B=0
  centre : central U (matrix A B K)
  core : Aᵀ*(U-matrix A B K)*B=0

theorem Critical.zero (p : Critical U A B K) (x : Dir m r) :
    pairing (U-matrix A B K) (speed A B K x)=0 := by
  rw [speed,p_add,central_act p.centre,(affine_zero _).mpr p.core,zero_add]

theorem isotropic_image (g : Aᵀ*std m ℂ*A=0) (M : Matrix (Fin r) (Idx m) ℂ) :
    (A*M)ᵀ*std m ℂ*(A*M)=0 := by
  rw [transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,← Matrix.mul_assoc (Aᵀ*_),g,
    Matrix.zero_mul,Matrix.mul_zero]

theorem critical_iff (a : LeftInv A) (b : LeftInv B)
    (g : Aᵀ*std m ℂ*A=0) (h : Bᵀ*std m ℂ*B=0) :
    Critical U A B K ↔ ∀ x : Dir m r, pairing (U-matrix A B K) (speed A B K x)=0 := by
  refine ⟨fun p => p.zero,fun w => ⟨a,b,g,h,?_,(affine_zero _).mp ?_⟩⟩
  · refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · rw [matrix,Matrix.mul_assoc A K]; exact isotropic_image g _
    · intro H t
      have k := w (0,⟨Hᵀ,transpose_lie t⟩,0)
      simpa [speed,action,matrix] using k
    · rw [transpose_transpose]
      have t := isotropic_image h (A*K)ᵀ
      rw [matrix,transpose_mul (A*K),transpose_transpose]
      rwa [transpose_mul B,transpose_transpose] at t
    intro H t
    rw [← transpose_sub,swap_trans,transpose_mul,transpose_transpose]
    have k := w (⟨Hᵀ,transpose_lie t⟩,0,0)
    simpa [speed,action,matrix] using k
  intro C
  simpa only [speed_slot] using w (slot C)

end SP03.Series.Flags.Bridge
end
