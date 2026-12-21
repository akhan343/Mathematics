module
public import SP03.CentreExtension
public import TauCeti.LinearAlgebra.Matrix.Rank.Closed
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! A best real approximation on the closed cone is stationary along
both symplectic actions, even on a smaller rank stratum. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Filter Topology
variable {m r : ℕ} {U Z : Mat m ℝ}

def realCone (m r : ℕ) : Set (Mat m ℝ) :=
  {Z | Zᵀ * std m ℝ * Z=0 ∧ Z * std m ℝ * Zᵀ=0 ∧ Z.rank ≤ r}

theorem cone_transpose (z : Z ∈ realCone m r) : Zᵀ ∈ realCone m r := by
  simp only [realCone,Set.mem_ofPred_eq,transpose_transpose,rank_transpose]
  exact ⟨z.2.1,z.1,z.2.2⟩

theorem cone_mul (z : Z ∈ realCone m r) {G : Mat m ℝ} (s : Sp G) : Z*G ∈ realCone m r := by
  refine ⟨?_,?_,(rank_mul_le_left _ _).trans z.2.2⟩
  · simp only [transpose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (std m ℝ),← Matrix.mul_assoc Zᵀ,← Matrix.mul_assoc Zᵀ,
        z.1,zero_mul,mul_zero]
  · rw [transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (std m ℝ),
      ← Matrix.mul_assoc G,← Matrix.mul_assoc G,sp_reverse s,← Matrix.mul_assoc Z,z.2.1]

theorem slide_line {K : Type} [Field K] [CharZero K] (v : Idx m → K) (t : K) :
    Sp (1 + t • (std m K * vecMulVec v v)) := by
  let J := std m K
  have zero : v ⬝ᵥ (J *ᵥ v)=0 := by
    apply add_self_eq_zero.mp
    conv => lhs; lhs; rw [dotProduct_mulVec,← mulVec_transpose,show Jᵀ=-J from std_transpose,
      neg_mulVec,neg_dotProduct,dotProduct_comm]
    exact neg_add_cancel _
  let A := vecMulVec v v
  have a : A*J*A=0 := by
    rw [Matrix.mul_assoc,show A=vecMulVec v v from rfl,mul_vecMulVec,vecMulVec_mul_vecMulVec,
      zero,zero_smul]
    ext; simp
  have h : Aᵀ=A := transpose_vecMulVec _ _
  change (1+t • (J*A))ᵀ*J*(1+t • (J*A))=J
  have j : J*J= -1 := std_square
  rw [transpose_add,transpose_one,transpose_smul,transpose_mul,h,show Jᵀ= -J from std_transpose,
    mul_neg,Matrix.add_mul,one_mul,Matrix.smul_mul,neg_mul,Matrix.mul_assoc A,j,mul_neg,mul_one,
    neg_neg,Matrix.mul_add,mul_one,Matrix.mul_smul,Matrix.add_mul,← Matrix.mul_assoc J,j,
    neg_mul,one_mul,Matrix.smul_mul,← Matrix.mul_assoc A,a,smul_zero,add_zero,smul_neg]
  abel

theorem optimum_line {D : Mat m ℝ} (best : ∀ t : ℝ, value U Z ≤ value U (Z+t • D)) :
    pairing (U-Z) D=0 := by
  have sym : pairing D (Z-U)=pairing (Z-U) D := by
    rw [pairing,← trace_transpose,transpose_mul,transpose_transpose]; rfl
  let b := pairing (Z-U) D
  let a := pairing D D
  let p (t : ℝ) := value U Z+t*b+t*b+t*(t*a)
  have h : IsLocalMin p 0 := by
    apply Eventually.of_forall
    intro t
    have e := best t
    rw [value, value,add_sub_right_comm,pairing,pairing,transpose_add,transpose_smul,
      Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_add,trace_add,
      trace_smul,trace_smul,trace_smul,trace_smul] at e
    unfold pairing at sym
    change p 0 ≤ p t
    simp only [p,value,b,a,pairing,zero_mul,add_zero]
    simp only [smul_eq_mul,sym] at e
    linarith
  have k := h.hasDerivAt_eq_zero
    ((((hasDerivAt_const (0:ℝ) (value U Z)).add ((hasDerivAt_id' _).mul_const b)).add
      ((hasDerivAt_id' _).mul_const b)).add ((hasDerivAt_id' _).mul ((hasDerivAt_id' _).mul_const a)))
  have h0 : b=0 := by simp only [zero_mul,mul_zero,add_zero,zero_add,one_mul] at k
                      exact add_self_eq_zero.mp k
  rw [← neg_sub Z U,pairing,transpose_neg,neg_mul,trace_neg,show ((Z-U)ᵀ*D).trace=0 from h0,neg_zero]

theorem skew_of_slide_tests {K : Type} [Field K] (R : Mat m K)
    (h : ∀ v : Idx m → K, (R * vecMulVec v v).trace=0) : skew R := by
  ext i j
  let a : Idx m → K := Pi.single i 1
  let b : Idx m → K := Pi.single j 1
  have eq := h (a+b)
  rw [mul_vecMulVec,trace_vecMulVec,mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add] at eq
  have a0 := h a
  have b0 := h b
  rw [mul_vecMulVec,trace_vecMulVec] at a0
  rw [mul_vecMulVec,trace_vecMulVec] at b0
  rw [a0,b0,zero_add,add_zero] at eq
  simp only [a,b,mulVec_single_one,dotProduct_single_one,col_apply] at eq
  exact eq_neg_of_add_eq_zero_left eq

theorem best_side (z : Z ∈ realCone m r) (best : IsMinOn (value U) (realCone m r) Z) :
    sideField U Z := by
  refine ⟨z.1,?_⟩
  let R := residual U Z
  have h (v : Idx m → ℝ) : (R * vecMulVec v v).trace=0 := by
    have e := optimum_line (U:=U) (Z:=Z) (D:=Z*(std m ℝ*vecMulVec v v)) (fun t => by
      simpa only [Set.mem_ofPred_eq,Matrix.mul_add,Matrix.mul_smul,mul_one] using best (cone_mul z (slide_line v t)))
    simpa only [R,residual,pairing,Matrix.mul_assoc] using e
  exact skew_of_slide_tests R h

theorem best_both (z : Z ∈ realCone m r) (best : IsMinOn (value U) (realCone m r) Z) :
    sideField U Z ∧ sideField Uᵀ Zᵀ := by
  have t (V Y : Mat m ℝ) : value Vᵀ Yᵀ=value V Y := by
    rw [value,← transpose_sub,pairing,transpose_transpose,trace_mul_comm]; rfl
  refine ⟨best_side z best,best_side (cone_transpose z) ?_⟩
  intro W h
  have e := best (cone_transpose h)
  change value U Z ≤ value U Wᵀ at e
  change value Uᵀ Zᵀ ≤ value Uᵀ W
  rw [t]
  rwa [← t U Wᵀ,transpose_transpose] at e

end SP03.Series
end
