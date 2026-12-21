module
public import SP03.FrameOrbit

/-! Polynomial paths in each rank of the central incidence. The
normal covector transforms by inverse transpose on each side. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {G H U V Y Z W W' : ComplexMat m}

def carry (G H Z : ComplexMat m) := G*Z*Hᵀ
def covary (G H W : ComplexMat m) := (sharp G)ᵀ*W*sharp H

theorem carry_tr (G H Z : ComplexMat m) : (carry G H Z)ᵀ=carry H G Zᵀ := by
  simp [carry,Matrix.mul_assoc]
theorem covary_tr (G H W : ComplexMat m) : (covary G H W)ᵀ=covary H G Wᵀ := by
  simp [covary,Matrix.mul_assoc]
theorem uncarry (g : Sp G) (h : Sp H) (Z : ComplexMat m) :
    carry (sharp G) (sharp H) (carry G H Z)=Z := by
  rw [carry,carry,← Matrix.mul_assoc,← Matrix.mul_assoc,sharp_sp.mp g,one_mul,
    Matrix.mul_assoc,← transpose_mul,sharp_sp.mp h,transpose_one,mul_one]

theorem anticovary (g : Sp G) (h : Sp H) (W : ComplexMat m) :
    covary G H (covary (sharp G) (sharp H) W)=W := by
  rw [covary,covary,sharp_sharp,sharp_sharp,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← transpose_mul,mul_eq_one_comm.mp (sharp_sp.mp g),transpose_one,one_mul,
    Matrix.mul_assoc,mul_eq_one_comm.mp (sharp_sp.mp h),mul_one]

theorem sharp_symplectic (g : Sp G) : Sp (sharp G) := by
  rw [sharp_sp,sharp_sharp]
  exact mul_eq_one_comm.mp (sharp_sp.mp g)

theorem carry_le (G H Z : ComplexMat m) : (carry G H Z).rank ≤ Z.rank :=
  (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem carry_rank (g : Sp G) (h : Sp H) (Z : ComplexMat m) :
    (carry G H Z).rank=Z.rank :=
  le_antisymm (carry_le _ _ _) ((congrArg Matrix.rank (uncarry g h Z)).symm.le.trans (carry_le _ _ _))

def normalEq (Z W : ComplexMat m) :=
  Zᵀ*std m ℂ*Z=0 ∧ skew (Wᵀ*Z*std m ℂ)

def incident (Z W : ComplexMat m) := normalEq Z W ∧ normalEq Zᵀ Wᵀ

theorem incident_iff : central U Z ↔ incident Z (U-Z) := by
  simp only [central,incident,normalEq,central_side_eq,residual,transpose_sub]

theorem normal_move (H : ComplexMat m) (g : Sp G) (p : normalEq Z W) :
    normalEq (carry G H Z) (covary G H W) := by
  have j : Hᵀ*std m ℂ=std m ℂ*sharp H := by
    rw [sharp,mul_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,std_square,neg_mul,
      one_mul,neg_mul,neg_neg]
  constructor
  · rw [carry,transpose_mul,transpose_mul,transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (std m ℂ),← Matrix.mul_assoc Gᵀ,← Matrix.mul_assoc Gᵀ,
      show Gᵀ*std m ℂ*G=_ from g,← Matrix.mul_assoc Zᵀ,← Matrix.mul_assoc (Zᵀ*std m ℂ),
      p.1,zero_mul,mul_zero]
  · have t : (covary G H W)ᵀ * carry G H Z * std m ℂ =
        (sharp H)ᵀ*(Wᵀ*Z*std m ℂ)*sharp H := by
      simp only [carry,covary,transpose_mul,transpose_transpose,Matrix.mul_assoc,j,
        ← Matrix.mul_assoc (sharp G) G,sharp_sp.mp g,one_mul]
    have k := p.2
    rw [t]
    change skew ((sharp H)ᵀ * (Wᵀ*Z*std m ℂ) * sharp H)
    rw [skew,transpose_mul,transpose_mul,transpose_transpose,show (Wᵀ*Z*std m ℂ)ᵀ=_ from k,
      neg_mul,mul_neg,← Matrix.mul_assoc]

theorem incident.move (p : incident Z W) (g : Sp G) (h : Sp H) :
    incident (carry G H Z) (covary G H W) := by
  refine ⟨normal_move H g p.1,?_⟩
  rw [carry_tr,covary_tr]
  exact normal_move G h p.2

theorem normal_combo (p : normalEq Z W) (q : normalEq Z W') (a b : ℂ) :
    normalEq Z (a • W+b • W') := by
  refine ⟨p.1,?_⟩
  have l := p.2
  have k := q.2
  simp only [transpose_add,transpose_smul,Matrix.add_mul,Matrix.smul_mul]
  unfold skew at *
  rw [transpose_add,transpose_smul,transpose_smul,l,k,smul_neg,smul_neg,neg_add]

theorem incident.combo (p : incident Z W) (q : incident Z W') (a b : ℂ) :
    incident Z (a • W+b • W') := by
  refine ⟨normal_combo p.1 q.1 _ _,?_⟩
  rw [transpose_add,transpose_smul,transpose_smul]
  exact normal_combo p.2 q.2 _ _

theorem sharp_path {A : ℂ → ComplexMat m} (a : PolyMat A) : PolyMat fun t => sharp (A t) := by
  have b : PolyMat (fun t => (A t)ᵀ) := fun i j => a j i
  let j := PolyMat.const (std m ℂ)
  simpa only [sharp,neg_one_smul] using PolyMat.smul (PolyFn.const (-1)) ((j.mul b).mul j)

theorem centre_path (a : central U Z) (b : central V Y) (e : Z.rank=Y.rank) :
    ∃ P Q : ℂ → ComplexMat m, PolyMat P ∧ PolyMat Q ∧ P 0=U ∧ P 1=V ∧ Q 0=Z ∧ Q 1=Y ∧
      ∀ t, central (P t) (Q t) ∧ (Q t).rank=Z.rank := by
  obtain ⟨G,H,g,h,l⟩ := centre_orbit a b e
  obtain ⟨A,mA,a₀,a₁,s⟩ := sp_path (identity_sp _) g
  obtain ⟨B,mB,b₀,b₁,r⟩ := sp_path (identity_sp _) h
  let L := covary (sharp G) (sharp H) (V-Y)
  have v : incident Z L := by
    have c := (incident_iff.mp b).move (sharp_symplectic g) (sharp_symplectic h)
    rw [show Y=carry G H Z from l.symm,uncarry g h] at c
    unfold L
    rw [show Y=carry G H Z from l.symm]
    exact c
  let D := fun t : ℂ => (1-t) • (U-Z)+t • L
  have mD : PolyMat D :=
    (PolyMat.smul ((PolyFn.const 1).sub .var) (.const _)).add (PolyMat.smul .var (.const _))
  let Q := fun t => carry (A t) (B t) Z
  let R := fun t => covary (A t) (B t) (D t)
  have mQ : PolyMat Q := (mA.mul (.const _)).mul (B:=fun t => (B t)ᵀ) (fun i j => mB j i)
  have mR : PolyMat R :=
    ((PolyMat.mul (A:=fun t => (sharp (A t))ᵀ) (fun i j => sharp_path mA j i) mD)).mul
      (sharp_path mB)
  have o : Q 0=Z := by simp [Q,a₀,b₀,carry]
  have u : Q 1=Y := by unfold Q; rw [a₁,b₁]; exact l
  refine ⟨_,Q,mQ.add mR,mQ,?_,?_,o,u,fun t => ⟨incident_iff.mpr ?_,carry_rank (s t) (r t) Z⟩⟩
  · simp [o,R,a₀,b₀,covary,D]
  · unfold R
    rw [u,a₁,b₁]
    simp only [D,sub_self,zero_smul,one_smul,zero_add,L,anticovary g h]
    abel
  · rw [add_sub_cancel_left]
    exact ((incident_iff.mp a).combo v _ _).move (s t) (r t)
end SP03.Series
end
