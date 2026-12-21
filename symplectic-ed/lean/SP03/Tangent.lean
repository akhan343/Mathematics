module
public import SP03.Differential
public import Mathlib.Data.Sym.Card

/-! Full rank of the independent symplectic constraints, the tangent
space dimension, and the ordinary-transpose first variation. -/
@[expose] public section
noncomputable section
namespace SP03
open Matrix Module
variable {m : ℕ} {X U H : ComplexMat m}

def constraint (X : ComplexMat m) := Xᵀ * std m ℂ * X - std m ℂ
def constraintJac (X : ComplexMat m) : End ℂ (ComplexMat m) where
  toFun := altPart X
  map_add' H K := by
    simp only [altPart,transpose_add,Matrix.add_mul,Matrix.mul_add]
    abel
  map_smul' c H := by
    simp only [altPart,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_add]
    rfl

theorem constraint_deriv (X H : ComplexMat m) :
    HasDerivAt (fun t : ℂ => flat (constraint (X + t • H)))
      (flat (constraintJac X H)) 0 := by
  have e (t : ℂ) : constraint (X+t • H) = constraint X + t • altPart X H +
      t^2 • (Hᵀ * std m ℂ * H) := by
    simp only [constraint,altPart,transpose_add,transpose_smul,Matrix.add_mul,Matrix.mul_add,
      Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul,pow_two]
    abel
  simp only [e,flat_add,flat_smul]
  simpa only [Nat.reduceSub,pow_one,mul_zero,zero_smul,add_zero] using!
    (line_deriv (flat (constraint X)) (flat (altPart X H))).add
      ((hasDerivAt_pow 2 (0:ℂ)).smul_const (flat (Hᵀ * std m ℂ * H)))

theorem constraint_range (sp : Sp X) (A : ComplexMat m) :
    A ∈ (constraintJac X).range ↔ skew A := by
  constructor
  · rintro ⟨H,rfl⟩
    change (altPart X H)ᵀ = -altPart X H
    simp [altPart,Matrix.mul_assoc,add_comm]
  · intro k
    let B := (2:ℂ)⁻¹ • A
    refine ⟨-(X * std m ℂ * B),?_⟩
    change altPart X _ = _
    rw [alt_of_sp sp,show B = _ from rfl,transpose_smul,show Aᵀ = _ from k,
      smul_neg,sub_neg_eq_add,← smul_add,← two_smul ℂ A,
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem tangent_symm (X H : ComplexMat m) :
    H ∈ (constraintJac X).ker ↔ (Xᵀ * std m ℂ * H)ᵀ = Xᵀ * std m ℂ * H := by
  change Hᵀ * std m ℂ * X + Xᵀ * std m ℂ * H = 0 ↔ _
  rw [transpose_mul,transpose_mul,transpose_transpose,std_transpose,neg_mul,mul_neg,
    ← Matrix.mul_assoc,neg_eq_iff_add_eq_zero]

theorem solve_alt (sp : Sp X) (A : ComplexMat m) :
    Xᵀ * std m ℂ * (-(X * std m ℂ * A)) = A := by
  rw [mul_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,show Xᵀ * std m ℂ * X = _ from sp,
    std_square,neg_mul,one_mul,neg_neg]

theorem undo_alt (sp : Sp X) (H : ComplexMat m) :
    -(X * std m ℂ * (Xᵀ * std m ℂ * H)) = H := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,sp_reverse sp,std_square,neg_mul,one_mul,neg_neg]

theorem tangent_iff (sp : Sp X) (H : ComplexMat m) :
    H ∈ (constraintJac X).ker ↔ ∃ K, lie K ∧ H = X*K := by
  constructor
  · intro t
    refine ⟨std m ℂ * (-(Xᵀ * std m ℂ * H)),lie_iff.mpr
      ⟨_,by rw [transpose_neg,(tangent_symm X H).mp t],rfl⟩,?_⟩
    rw [← Matrix.mul_assoc,mul_neg,undo_alt sp]
  · rintro ⟨K,k,rfl⟩
    change altPart X (X*K) = 0
    rw [altPart,transpose_mul,Matrix.mul_assoc Kᵀ,Matrix.mul_assoc Kᵀ,
      ← Matrix.mul_assoc (Xᵀ * std m ℂ),show Xᵀ * std m ℂ * X = _ from sp]
    exact k

def symFrom (f : Sym2 (Idx m) → ℂ) : ComplexMat m := of fun i j => f s(i,j)
theorem symFrom_symm (f : Sym2 (Idx m) → ℂ) : (symFrom f)ᵀ = symFrom f := by
  ext i j
  exact congrArg f Sym2.eq_swap

def tangentMap (sp : Sp X) : (Sym2 (Idx m) → ℂ) →ₗ[ℂ] (constraintJac X).ker where
  toFun f := ⟨-(X * std m ℂ * symFrom f),by rw [tangent_symm,solve_alt sp,symFrom_symm]⟩
  map_add' f g := by
    apply Subtype.ext
    change -(X * std m ℂ * (symFrom f + symFrom g)) = _
    rw [Matrix.mul_add,neg_add]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    change -(X * std m ℂ * (c • symFrom f)) = _
    rw [Matrix.mul_smul,← smul_neg]
    rfl

theorem tangent_bijective (sp : Sp X) : Function.Bijective (tangentMap sp) := by
  constructor
  · intro f g h
    have e := congrArg (fun H : (constraintJac X).ker => Xᵀ * std m ℂ * H.val) h
    change Xᵀ * std m ℂ * (-(X * std m ℂ * symFrom f)) =
      Xᵀ * std m ℂ * (-(X * std m ℂ * symFrom g)) at e
    rw [solve_alt sp,solve_alt sp] at e
    funext i
    exact Sym2.inductionOn i fun j k => congrArg (fun A : ComplexMat m => A j k) e
  · intro H
    let Y := Xᵀ * std m ℂ * H.val
    have s : Yᵀ = Y := (tangent_symm _ _).mp H.property
    let f := Sym2.lift (⟨fun j k => Y j k,fun i j =>
      congrArg (fun A : ComplexMat m => A j i) s⟩ :
      {f : Idx m → Idx m → ℂ // ∀ i j, f i j = f j i})
    refine ⟨f,Subtype.ext ?_⟩
    have e : symFrom f = Y := by ext i j; simp only [symFrom,f,of_apply,Sym2.lift_mk]
    change -(X * std m ℂ * symFrom f) = _
    rw [e]
    exact undo_alt sp H.val

theorem tangent_dimension (sp : Sp X) :
    finrank ℂ (constraintJac X).ker = m*(2*m+1) := by
  let e := LinearEquiv.ofBijective (tangentMap sp) (tangent_bijective sp)
  rw [← e.finrank_eq,Module.finrank_fintype_fun_eq_card,Sym2.card,Nat.choose_two_right]
  simp only [Idx,Fintype.card_sum,Fintype.card_fin,Nat.add_sub_cancel]
  rw [show (m+m+1)*(m+m) = m*(2*m+1)*2 by ring,Nat.mul_div_cancel _ (by decide)]

theorem constraint_rank (sp : Sp X) :
    finrank ℂ (constraintJac X).range = 2*m*m-m := by
  have r := (constraintJac X).finrank_range_add_finrank_ker
  rw [tangent_dimension sp,Module.finrank_matrix] at r
  simp only [Idx,Fintype.card_sum,Fintype.card_fin,Module.finrank_self,mul_one] at r
  have e : (m+m)*(m+m) = 2*m*m + (2*m*m) := by ring
  have a : m*(2*m+1) = 2*m*m+m := by ring
  rw [e,a] at r
  omega

theorem first_variation (U X H : ComplexMat m) :
    HasDerivAt (fun t : ℂ => value U (X+t • H)) (-2 * pairing (U-X) H) 0 := by
  have tr : (Hᵀ * (U-X)).trace = ((U-X)ᵀ * H).trace := by
    rw [← trace_transpose (Hᵀ * (U-X)),transpose_mul,transpose_transpose]
  have e (t : ℂ) : value U (X+t • H) =
      value U X + t • (-2 * pairing (U-X) H) + t^2 • pairing H H := by
    rw [value,value,pairing,pairing,pairing,pairing,
      show X + t • H - U = -(U-X) + t • H by abel,← neg_sub U X]
    simp only [transpose_add,transpose_neg,transpose_smul,Matrix.mul_add,Matrix.add_mul,
      Matrix.smul_mul,Matrix.mul_smul,neg_mul,mul_neg,trace_add,trace_neg,trace_smul,
      smul_eq_mul,tr]
    ring
  simp_rw [e]
  simpa only [Nat.reduceSub,pow_one,mul_zero,zero_smul,add_zero] using!
    (line_deriv (value U X) (-2 * pairing (U-X) H)).add
      ((hasDerivAt_pow 2 (0:ℂ)).smul_const (pairing H H))

theorem stationary_iff (U X : ComplexMat m) :
    critical U X ↔ Sp X ∧ ∀ H ∈ (constraintJac X).ker,
      HasDerivAt (fun t : ℂ => value U (X+t • H)) 0 0 := by
  constructor
  · rintro ⟨sp,c⟩
    refine ⟨sp,fun H h => ?_⟩
    obtain ⟨K,k,rfl⟩ := (tangent_iff sp H).mp h
    simpa only [c K k,mul_zero] using first_variation U X (X*K)
  · rintro ⟨sp,c⟩
    refine ⟨sp,fun K k => ?_⟩
    have z := (first_variation U X (X*K)).unique
      (c _ ((tangent_iff sp _).mpr ⟨K,k,rfl⟩))
    exact (mul_eq_zero.mp z).resolve_left (by norm_num)

end SP03
end
