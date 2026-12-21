module
public import SP03.GeoBridgeForm

/-! For independent data the entire nullspace of the affine constrained Hessian fixes the tensor. Proof by generic derivations, without restricting the rank of the tensor core. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags.Bridge
open Matrix Gauge
variable {m r : ℕ} {U Z W : ComplexMat m} {A B : Tall m r ℂ} {K : Sq r ℂ}

variable {d : Derivation ℚ ℂ ℂ} {x y : Dir m r}

structure Along (d : Derivation ℚ ℂ ℂ) (x : Dir m r) (A B : Tall m r ℂ) (K : Sq r ℂ) : Prop where
  left : diff (deriv d) A=x.1.val*A
  right : diff (deriv d) B=x.2.1.val*B
  core : diff (deriv d) K=x.2.2

theorem along_point (p : Critical U A B K) (d : Derivation ℚ ℂ ℂ) :
    ∃ x : Dir m r, Along d x A B K := by
  obtain ⟨x,h,g,k⟩ := (full_chart p.left p.right (diff (deriv d) K)).mp
    ⟨diff_motion d p.leftIso,diff_motion d p.rightIso⟩
  exact ⟨x,h,g,k⟩

def deriveDir (d : Derivation ℚ ℂ ℂ) (y : Dir m r) : Dir m r :=
  (⟨md d y.1.val,derive_lie d y.1.property⟩,
    ⟨md d y.2.1.val,derive_lie d y.2.1.property⟩,diff (deriv d) y.2.2)

theorem md_sum (d : Derivation ℚ ℂ ℂ) (A B : ComplexMat m) :
    md d (A+B)=md d A+md d B := by
  ext i j; exact map_add d _ _

theorem Along.product (a : Along d x A B K) (C : Sq r ℂ) :
    md d (matrix A B C) = action x (matrix A B C) + matrix A B (diff (deriv d) C) := by
  change diff (deriv d) (A*C*Bᵀ)=_
  rw [dmul (deriv_rule d),dmul (deriv_rule d),dtr,a.left,a.right]
  simp only [matrix,action,Matrix.add_mul,transpose_mul,Matrix.mul_assoc]
  abel

theorem Along.tensor (a : Along d x A B K) : md d (matrix A B K) = speed A B K x := by
  rw [a.product,a.core]; rfl

theorem Along.mixed (a : Along d x A B K) (y : Dir m r) :
    md d (speed A B K y)=second A B K x y + speed A B K (deriveDir d y) := by
  rw [speed,md_sum,a.product,action,md_sum,md_mul,md_mul,a.tensor]
  simp only [second,speed,deriveDir,action,
    show md d y.2.1.valᵀ = (md d y.2.1.val)ᵀ from rfl]
  abel

theorem reciprocal (p : Critical U A B K) (a : Along d x A B K) (y : Dir m r) :
    hess U A B K x y = pairing (md d U) (speed A B K y) := by
  have eq := congrArg d (p.zero y)
  rw [md_pairing,md_sub0,a.tensor,a.mixed,p_left,p_add,p.zero,map_zero] at eq
  unfold hess
  linear_combination -eq

theorem rigid (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (k : ∀ y : Dir m r, hess U A B K x y=0) :
    speed A B K x=0 := by
  ext i j
  obtain ⟨d,f⟩ := independent_free a (flat (Matrix.single i j 1))
  have e : md d U=Matrix.single i j 1 := Matrix.ext fun i j => f (i,j)
  obtain ⟨w,o⟩ := along_point p d
  have m := reciprocal p o x
  rw [hess_symm p,k,e,pairing,transpose_single,trace_single_mul,one_smul] at m
  exact m.symm

def incidenceSpeed (W : ComplexMat m) (A B : Tall m r ℂ) (x : Dir m r) :=
  (x.1.val*A)ᵀ * W * B + Aᵀ * W * (x.2.1.val*B)

theorem core_variation (x : Dir m r) (W : ComplexMat m) (C : Sq r ℂ) :
    pairing W (action x (matrix A B C)) = ((incidenceSpeed W A B x)ᵀ * C).trace := by
  have z : action x (matrix A B C) =
      matrix (x.1.val*A) B C + matrix A (x.2.1.val*B) C := by
    simp only [action,matrix,transpose_mul,Matrix.mul_assoc]
  rw [z,p_add,affine_test,affine_test,incidenceSpeed,transpose_add,Matrix.add_mul,trace_add]

theorem kernel_iff (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K) (x : Dir m r) :
    (∀ y : Dir m r, hess U A B K x y=0) ↔
      speed A B K x=0 ∧ incidenceSpeed (U-matrix A B K) A B x=0 := by
  constructor
  · intro h
    have e := rigid a p h
    refine ⟨e,?_⟩
    ext i j
    have z := h (slot (Matrix.single i j 1))
    rw [hess,second,e,act_zero,zero_add,core_variation,pairing_swap,p_zero,zero_sub,
      neg_eq_zero,slot,trace_mul_single,transpose_apply,MulOpposite.op_one,one_smul] at z
    exact z
  rintro ⟨e,f⟩ y
  rw [hess,second,e,act_zero,zero_add,core_variation,pairing_swap,p_zero,f,
    transpose_zero,Matrix.zero_mul,trace_zero,sub_zero]

end SP03.Series.Flags.Bridge
end
