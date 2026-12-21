module
public import SP03.SteinOperator
public import SP03.SteinTransfer

/-! The cleared Stein determinant and the two big cells. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

variable {R L : Type} [CommRing R] [CommRing L]
def top (z : R) (X : Mat m R) : Block m R :=
  let W : Mat m R := fromBlocks 0 1 1 0
  ((1-z • W) * X * (1+z • W)).toBlocks₁₁

def guard (z : R) (U X : Mat m R) :=
  let a := top z U
  let A := top z X
  a.det * A.det * (pencil ((4:R) • A - a) a).det

theorem map_top (f : R →+* L) (z : R) (X : Mat m R) :
    (top z X).map f=top (f z) (X.map f) := by
  have h : (fromBlocks 0 1 1 0 : Mat m R).map f = (fromBlocks 0 1 1 0 : Mat m L) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.one_apply,apply_ite f]
  have t (M : Mat m R) : M.toBlocks₁₁.map f=(M.map f).toBlocks₁₁ := rfl
  unfold top
  simp only [t,Matrix.map_mul,Matrix.map_add f (map_add f),Matrix.map_sub f (map_sub f),
    Matrix.map_one f (map_zero f) (map_one f),Matrix.map_smulₛₗ f f z (map_mul f z),h]

theorem natural (f : R →+* L) (z : R) (U X : Mat m R) :
    f (guard z U X) = guard (f z) (U.map f) (X.map f) := by
  have t (A : Block m R) : (tensor A).map f=tensor (A.map f) := by
    ext; simp [tensor]
  unfold guard pencil
  dsimp only
  have d {ι : Type} [DecidableEq ι] [Fintype ι] (M : Matrix ι ι R) :
      f M.det=(M.map f).det := f.map_det M
  rw [map_mul,map_mul,d,d,d]
  simp only [Matrix.map_sub f (map_sub f),t,Matrix.map_smulₛₗ f f (4:R) (map_mul f 4),
    map_top,map_ofNat]

theorem relative_action (a C Y : Sq m) :
    pencil (a*C) a *ᵥ vec Y = vec (a*action C Y*aᵀ) := by
  rw [pencil_action,action,transpose_mul,Matrix.mul_sub,Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

theorem relative (a C : Sq m) (h : IsUnit a.det) :
    IsUnit (pencil (a*C) a).det ↔ Regular C := by
  rw [← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit,regular_iff]
  constructor
  · intro f Y Z e
    exact vec_inj (f (by rw [relative_action,relative_action,e]))
  intro f x y e
  change pencil (a*C) a *ᵥ vec (unvec x)=pencil (a*C) a *ᵥ vec (unvec y) at e
  rw [relative_action,relative_action] at e
  have w := congrArg (fun M => a⁻¹*M*a⁻¹ᵀ) (vec_inj e)
  have p (B : Sq m) : a⁻¹*(a*B*aᵀ)*a⁻¹ᵀ=B := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,nonsing_inv_mul _ h,
      Matrix.one_mul,Matrix.mul_assoc,mul_it h,Matrix.mul_one]
  rw [p,p] at w
  exact congrArg vec (f w)

theorem mul_var {a A : Sq m} (h : IsUnit a.det) :
    a * variableC (a⁻¹*A)=(4:ℂ) • A-a := by
  rw [variableC,Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,mul_nonsing_inv _ h,
    Matrix.one_mul,Matrix.mul_one]

theorem guard_iff (z : ℂ) (U X : ComplexMat m) :
    guard z U X ≠ 0 ↔ IsUnit (top z U).det ∧ IsUnit (top z X).det ∧
    Regular (variableC ((top z U)⁻¹*top z X)) := by
  unfold guard
  dsimp only
  simp only [Ne,mul_eq_zero,not_or,isUnit_iff_ne_zero]
  constructor
  · rintro ⟨⟨a,b⟩,k⟩
    have u := isUnit_iff_ne_zero.mpr a
    rw [← mul_var u] at k
    exact ⟨a,b,(relative _ _ u).mp (isUnit_iff_ne_zero.mpr k)⟩
  · rintro ⟨a,b,k⟩
    have u := isUnit_iff_ne_zero.mpr a
    rw [← mul_var u]
    exact ⟨⟨a,b⟩,isUnit_iff_ne_zero.mp ((relative _ _ u).mpr k)⟩

theorem regular_one : Regular (variableC (1:Sq m)) := by
  have e (Y : Sq m) : action (variableC 1) Y=(8:ℂ) • Y := by
    have t : variableC (1:Sq m)=(3:ℂ) • (1:Sq m) := by
      rw [variableC,show (4:ℂ)=3+1 by norm_num,add_smul,one_smul,add_sub_cancel_right]
    rw [action,t,transpose_smul,transpose_one,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,
      Matrix.mul_one,smul_smul,show (3:ℂ)*3=8+1 by norm_num,add_smul,one_smul,add_sub_cancel_right]
  rw [regular_iff]
  intro Y Z h
  rw [e,e] at h
  exact smul_right_injective _ (by norm_num : (8:ℂ)≠0) h

theorem double_unit (A : Sq m) : IsUnit ((2:ℂ) • A).det ↔ IsUnit A.det := by
  simp [isUnit_iff_ne_zero]

theorem reference (z : ℂ) (h : z*z= -1) : guard z (1:ComplexMat m) 1≠0 := by
  have e : top z (1:ComplexMat m)=(2:ℂ) • (1:Sq m) := by
    change ((1-z • Q m)*1*(1+z • Q m)).toBlocks₁₁=_
    rw [Matrix.mul_one,Matrix.mul_add,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,
      Matrix.smul_mul,Matrix.mul_smul,QQ,smul_smul,h,neg_one_smul]
    rw [show (1:ComplexMat m)-z • Q m + (z • Q m - -1) = (2:ℂ) • (1:ComplexMat m)
      by rw [two_smul]; abel]
    ext i j
    simp [toBlocks₁₁,Matrix.one_apply]
  have u := (double_unit (1:Sq m)).mpr (by simp)
  rw [guard_iff,e,nonsing_inv_mul _ u]
  exact ⟨u,u,regular_one⟩

theorem top_i (X : ComplexMat m) : top Complex.I X = (2:ℂ) • (split X).toBlocks₁₁ := by
  have e : (1-Complex.I • Q m)*X*(1+Complex.I • Q m)=(2:ℂ) • split X := by
    rw [split,P,N,rot,rot,neg_smul,← sub_eq_add_neg,Matrix.smul_mul,Matrix.smul_mul,
      smul_smul,mul_inv_cancel₀ (by norm_num),one_smul]
  exact congrArg toBlocks₁₁ e

theorem generic_guard {U X : ComplexMat m} (a : AlgebraicIndependent ℚ (flat U))
    (c : critical U X) :
    IsUnit (split U).toBlocks₁₁.det ∧
    Omega (variableC ((split U).toBlocks₁₁⁻¹ * (split X).toBlocks₁₁)) := by
  have cr : critical (1:ComplexMat m) 1 := by
    exact ⟨by simp [Sp],fun H _ => by simp [pairing]⟩
  have v := open_test (@guard m) (@natural m) a c cr
    (mul_ne_zero (reference _ Complex.I_mul_I) (reference _ (by rw [neg_mul_neg,Complex.I_mul_I])))
  rw [guard_iff,top_i,top_i,double_unit,double_unit] at v
  obtain ⟨h,j,k⟩ := v
  have w (A B : Sq m) (u : IsUnit A.det) : ((2:ℂ) • A)⁻¹*((2:ℂ) • B)=A⁻¹*B := by
    have e : (2:ℂ) • B=((2:ℂ) • A)*(A⁻¹*B) := by
      rw [Matrix.smul_mul,← Matrix.mul_assoc,mul_nonsing_inv _ u,Matrix.one_mul]
    rw [e,← Matrix.mul_assoc,nonsing_inv_mul _ ((double_unit _).mpr u),Matrix.one_mul]
  rw [w _ _ h] at k
  refine ⟨h,?_,k⟩
  rw [lead_var,det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
  exact h.inv.mul j
end SP03.Stein
