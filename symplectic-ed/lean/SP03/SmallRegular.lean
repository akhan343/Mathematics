module
public import SP03.SmallLinear

/-! Decomposing the target of the completed Jacobian into its three images. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix
variable {m : ℕ} {U Z T : ComplexMat m}

theorem tangent_dg (z : Sp Z) (L : ComplexMat m) : dg Z (Z * L)= sharp L + L := by
  rw [dg,sharp_mul,Matrix.mul_assoc,sharp_sp.mp z,Matrix.mul_one,
    ← Matrix.mul_assoc,sharp_sp.mp z,one_mul]

theorem tangent_dm (Z L : ComplexMat m) :
    dm Z (Z*L) = sharp L * middle Z + middle Z * rot L := by
  rw [dm,middle,sharp_mul,Matrix.mul_assoc,rot_mul,← Matrix.mul_assoc (sharp Z)]

theorem descale {A : Submodule ℂ (ComplexMat m)} {t : ℂ} (n : t ≠ 0)
    (g : t • T ∈ A) : T ∈ A := by
  have k := A.smul_mem t⁻¹ g
  rwa [inv_smul_smul₀ n] at k

theorem odd_range (h : Stationary U Z) (a : AlgebraicIndependent ℚ (flat U))
    (b : sharp T= -T) (c : rot T= -T) (d : middle Z*T=T*middle Z) :
    T ∈ LinearMap.range (jac U Z) := by
  let L := T*middle Z
  let H := Z*L
  have r := reflected h
  have f : sharp L= -L := by rw [show L=_ from rfl,sharp_mul,r.adj,b,mul_neg,d]
  have t : rot L= -L := by rw [show L=_ from rfl,rot_mul,r.stable,c,neg_mul]
  have j : dm Z H= -T+ -T := by
    rw [show H=_ from rfl,tangent_dm,f,t,neg_mul,mul_neg,
      show L=_ from rfl,Matrix.mul_assoc,r.sq,Matrix.mul_one,← Matrix.mul_assoc,
      d,Matrix.mul_assoc,r.sq,Matrix.mul_one]
  have w : dw Z H=0 := by rw [dw,j,sharp_add,adj_neg,b,neg_neg]; abel
  have p : dg Z H=0 := by rw [show H=_ from rfl,tangent_dg h.sp,f,neg_add_cancel]
  have q : db Z H= -((4:ℂ) • T) := by
    rw [db,j,sharp_add,adj_neg,b,neg_neg,← four_eq,four,boost,boost]; abel
  have e : edge U Z H=fixup (middle Z) Z (bracket H U) := by
    rw [edge,w,show ∀ B : ComplexMat m, cm 0 B=0 by intro B; simp [cm],cm_zero,add_zero]
  let R := LinearMap.range (jac U Z)
  have i : jac U Z H ∈ R := ⟨H,rfl⟩
  have v : edge U Z H ∈ R := by rw [e]; exact variations h a (adj_bracket _ _)
  change dg Z H + (db Z H + edge U Z H) ∈ R at i
  rw [p,q,zero_add] at i
  exact descale (by norm_num : (4:ℂ)≠0) (R.neg_mem_iff.mp ((R.add_mem_iff_left v).mp i))

theorem skew_range (h : Stationary U Z) (a : AlgebraicIndependent ℚ (flat U))
    (b : sharp T = -T) : T ∈ LinearMap.range (jac U Z) := by
  obtain ⟨i,j,k⟩ := partK_properties (reflected h) b
  have y := (LinearMap.range (jac U Z)).smul_mem (4:ℂ) (odd_range h a i j k)
  apply descale (by norm_num : (16:ℂ)≠0)
  rw [← partition h,four_eq]
  exact Submodule.add_mem _ (variations h a b) y

theorem self_range (h : Stationary U Z) (a : AlgebraicIndependent ℚ (flat U))
    (b : sharp T=T) : T ∈ LinearMap.range (jac U Z) := by
  let R := LinearMap.range (jac U Z)
  let H := Z*T
  have i : jac U Z H ∈ R := ⟨H,rfl⟩
  have j : db Z H + edge U Z H ∈ R := skew_range h a (by
    rw [sharp_add,adj_db,adj_edge h]; abel)
  change dg Z H + (db Z H + edge U Z H) ∈ R at i
  rw [show H=Z*T from rfl,tangent_dg h.sp,b,← two_smul ℂ] at i
  exact descale (by norm_num : (2:ℂ)≠0) ((R.add_mem_iff_left j).mp i)

theorem mixed_regular (h : Stationary U Z) (a : AlgebraicIndependent ℚ (flat U)) :
    Function.Bijective (jac U Z) := by
  suffices g : Function.Surjective (jac U Z) from
    ⟨LinearMap.injective_iff_surjective.mpr g,g⟩
  intro B
  change B ∈ LinearMap.range (jac U Z)
  have p := self_range h a (T:=B+sharp B) (by rw [sharp_add,sharp_sharp,add_comm])
  have q := skew_range h a (T:=B-sharp B) (by rw [sharp_sub,sharp_sharp,neg_sub])
  apply descale (by norm_num : (2:ℂ)≠0)
  rw [two_smul,show B+B=B+sharp B+(B-sharp B) by abel]
  exact Submodule.add_mem _ p q

end SP03.Series.Small
end
