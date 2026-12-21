module
public import SP03.PlaneLocal

/-! An intrinsic constraint on the residual of every rank-two central matrix. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


/-- A symplectically self-adjoint square-zero operator in the commutant. -/
def obstructs (R W : ComplexMat m) :=
  Wᵀ * std m ℂ = std m ℂ * W ∧ W * W=0 ∧
  W * Pencil.M (std m ℂ) R = Pencil.M (std m ℂ) R * W

def cross : Sq 2 ℂ := !![0,1;-1,0]
theorem cross_t : crossᵀ = -cross := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cross]
theorem cross_ne : cross ≠ 0 := fun e => one_ne_zero (α:=ℂ) (congrArg (fun P => P 0 1) e)

theorem proportional {S : Sq 2 ℂ} (s : Sᵀ = -S) : S=S 0 1 • cross := by
  have t (i j) : S j i= -S i j := congrArg (fun M => M i j) s
  have d (i) : S i i = 0 := add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp (t i i))
  ext i j; fin_cases i <;> fin_cases j <;> simp [d,cross,t 0 1]

theorem res_eigen {R : ComplexMat m} {S T : Sq 2 ℂ}
    (s : Sᵀ = -S) (t : Tᵀ = -T) (a : R*B=std m ℂ*A*S) (b : Rᵀ*A=std m ℂ*B*T) :
    Pencil.M (std m ℂ) R * B = (T 0 1*S 0 1) • B := by
  have j := std_square (m:=m) (F:=ℂ)
  have e : T*S = (T 0 1*S 0 1) • (-1 : Sq 2 ℂ) := by
    conv => lhs; rw [proportional t,proportional s]
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    congr 1
    ext i k; fin_cases i <;> fin_cases k <;> simp [cross,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [Pencil.M,Matrix.neg_mul,Matrix.mul_assoc,a,← Matrix.mul_assoc (std m ℂ) (std m ℂ),
    j,Matrix.one_mul,Matrix.mul_neg,neg_neg]
  rw [← Matrix.mul_assoc Rᵀ,b,Matrix.mul_assoc (std m ℂ*B),e,Matrix.mul_smul,Matrix.mul_neg,
    Matrix.mul_one,Matrix.mul_smul,Matrix.mul_neg,← Matrix.mul_assoc,j,Matrix.neg_mul,Matrix.one_mul,neg_neg]

def wedge (B : Frame m ℂ) := B*cross*Bᵀ*std m ℂ

theorem wedge_ne (v : Fᵀ*B=1) : wedge B ≠ 0 := by
  intro h
  apply cross_ne
  have r := congrArg (fun N => Fᵀ*(N*std m ℂ)*F) h
  simp only [wedge,Matrix.mul_assoc,std_square,Matrix.mul_neg,Matrix.mul_one,
    Matrix.neg_mul,back_pair v,Matrix.zero_mul,Matrix.mul_zero] at r
  simpa only [← Matrix.mul_assoc,v,Matrix.one_mul,neg_eq_zero] using r

theorem wedge_obstructs {R : ComplexMat m} {q : ℂ} (i : Bᵀ*std m ℂ*B=0)
    (k : Pencil.M (std m ℂ) R * B=q • B) : obstructs R (wedge B) := by
  let M := Pencil.M (std m ℂ) R
  have b : Mᵀ*std m ℂ=std m ℂ*M := by
    simp [M,Pencil.M,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (std m ℂ) (std m ℂ),std_square,Matrix.neg_mul,Matrix.one_mul,neg_neg]
  have e : Bᵀ*std m ℂ*M=q • (Bᵀ*std m ℂ) := by
    rw [Matrix.mul_assoc,← b,← Matrix.mul_assoc,← transpose_mul,show M*B=_ from k,
      transpose_smul,Matrix.smul_mul]
  refine ⟨?_,?_,?_⟩
  · simp only [wedge,transpose_mul,transpose_transpose,cross_t,std_transpose,Matrix.neg_mul,
      Matrix.mul_neg,neg_neg,Matrix.mul_assoc]
  · have a : wedge B*B=0 := by
      rw [wedge,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Bᵀ,i,Matrix.mul_zero]
    rw [show wedge B * wedge B=wedge B * (B*cross*Bᵀ*std m ℂ) by rfl,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,a,Matrix.zero_mul,
      Matrix.zero_mul,Matrix.zero_mul]
  · change wedge B*M=M*wedge B
    rw [wedge,Matrix.mul_assoc (B*cross),Matrix.mul_assoc (B*cross),e,Matrix.mul_smul,
      ← Matrix.mul_assoc M,← Matrix.mul_assoc M,show M*B=_ from k,
      Matrix.smul_mul,Matrix.smul_mul]

theorem residual_obstruction (c : central U X) (r : X.rank=2) :
    ∃ W, W ≠ 0 ∧ obstructs (U-X) W := by
  obtain ⟨A,B,E,F,p,v,w⟩ := thin_factor X r
  have h := incident_iff.mp c
  have za : skew ((U-X)*B*Aᵀ*std m ℂ) := by
    simpa only [p,transpose_mul,transpose_transpose,Matrix.mul_assoc] using h.2.2
  have zb : skew ((U-X)ᵀ*A*Bᵀ*std m ℂ) := by
    simpa only [p,Matrix.mul_assoc] using h.1.2
  obtain ⟨s,y⟩ := recover v za
  obtain ⟨t,z⟩ := recover w zb
  have i := (frame_of_factor ⟨_,w⟩ v (by
    simpa only [p,transpose_mul,transpose_transpose] using c.2.1)).1
  exact ⟨_,wedge_ne w,wedge_obstructs i (res_eigen s t y z)⟩

end SP03.Series.Gauge.Plane
end

