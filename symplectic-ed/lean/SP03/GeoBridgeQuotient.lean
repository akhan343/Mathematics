module
public import SP03.GeoBridgeProjective
public import Mathlib.LinearAlgebra.Quotient.Bilinear

/-! The Hessian descends through frame changes and radial rescalings. Its kernel on the quotient consists of exactly the tangent vectors in the fixed-center incidence fiber. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags.Bridge
open Matrix Gauge
variable {m r : ℕ} {U Z W : ComplexMat m} {A B : Tall m r ℂ} {K : Sq r ℂ}

/-- The first two components change bases of the frames. The third
condition says the core changes by the induced basis change and a scalar. -/
def trivialMotion (A B : Tall m r ℂ) (K : Sq r ℂ) : Submodule ℂ (Dir m r) where
  carrier := {x | ∃ P Q : Sq r ℂ, x.1.val*A=A*P ∧ x.2.1.val*B=B*Q ∧
            ∃ c : ℂ, speed A B K x=c • matrix A B K}
  zero_mem' := by
    refine ⟨0,0,by simp,by simp,0,?_⟩
    change velocity A B K 0=_
    rw [map_zero,zero_smul]
  add_mem' := by
    rintro x y ⟨P,Q,u,v,c,k⟩ ⟨R,S,h,t,d,b⟩
    refine ⟨P+R,Q+S,?_,?_,c+d,?_⟩
    · change (x.1.val+y.1.val)*A=_
      rw [Matrix.add_mul,u,h,Matrix.mul_add]
    · change (x.2.1.val+y.2.1.val)*B=_
      rw [Matrix.add_mul,v,t,Matrix.mul_add]
    change velocity A B K (x+y)=_
    rw [map_add,add_smul]
    exact congrArg₂ (·+·) k b
  smul_mem' := by
    rintro s x ⟨P,Q,u,v,c,k⟩
    refine ⟨s • P,s • Q,?_,?_,s*c,?_⟩
    · change (s • x.1.val)*A=_
      rw [Matrix.smul_mul,u,Matrix.mul_smul]
    · change (s • x.2.1.val)*B=_
      rw [Matrix.smul_mul,v,Matrix.mul_smul]
    change velocity A B K (s • x)=_
    rw [map_smul,← smul_smul]
    exact congrArg (s • ·) k

theorem matrix_injective (a : LeftInv A) (b : LeftInv B) :
    Function.Injective (matrix A B) := by
  obtain ⟨E,e⟩ := a
  obtain ⟨F,f⟩ := b
  have z (C : Sq r ℂ) : Eᵀ * matrix A B C * F=C := by
    rw [matrix,← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.one_mul,
      Matrix.mul_assoc,back_pair f,Matrix.mul_one]
  intro C D h
  rw [← z C,h,z]

theorem trivial_iff (a : LeftInv A) (b : LeftInv B) (x : Dir m r) :
    x∈trivialMotion A B K ↔ ∃ P Q : Sq r ℂ, x.1.val*A=A*P ∧ x.2.1.val*B=B*Q ∧
      ∃ c : ℂ, x.2.2 = c • K - P*K - K*Qᵀ := by
  have e (P Q : Sq r ℂ) (u : x.1.val*A=A*P) (v : x.2.1.val*B=B*Q) (c : ℂ) :
      speed A B K x=c • matrix A B K ↔ x.2.2=c • K-P*K-K*Qᵀ := by
    have g : speed A B K x=matrix A B (P*K + K*Qᵀ + x.2.2) := by
      rw [speed_expand,u,v,core_add,core_add]
      simp only [matrix,transpose_mul,Matrix.mul_assoc]
    rw [g,← core_smul,(matrix_injective a b).eq_iff]
    constructor <;> intro h <;> rw [← sub_eq_zero] <;> rw [← sub_eq_zero] at h <;>
      linear_combination (norm:=abel) h
  constructor
  · rintro ⟨P,Q,u,v,c,h⟩
    exact ⟨P,Q,u,v,c,(e P Q u v c).mp h⟩
  rintro ⟨P,Q,u,v,c,h⟩
  exact ⟨P,Q,u,v,c,(e P Q u v c).mpr h⟩

theorem zero_trivial (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (n : matrix A B K≠0) : trivialMotion A B K ≤ LinearMap.ker (logHess p) := by
  rintro x ⟨P,Q,u,v,z⟩
  refine (log_kernel a p n x).mpr ⟨z,?_⟩
  rw [incidenceSpeed,u,v,transpose_mul,Matrix.mul_assoc Pᵀ,Matrix.mul_assoc Pᵀ,
    ← Matrix.mul_assoc (Aᵀ*_),p.core,Matrix.zero_mul,Matrix.mul_zero,add_zero]

abbrev Tangent (A B : Tall m r ℂ) (K : Sq r ℂ) := Dir m r ⧸ trivialMotion A B K

def quotientHess (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (n : matrix A B K≠0) : Tangent A B K →ₗ[ℂ] Module.Dual ℂ (Tangent A B K) :=
  let z := zero_trivial a p n
  (logHess p).liftQ₂ _ _ z (by
    intro x h
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    rw [LinearMap.flip_apply,logHess_symm p,LinearMap.mem_ker.mp (z h),LinearMap.zero_apply])

theorem quotient_symm (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (n : matrix A B K≠0) (x y : Tangent A B K) :
    quotientHess a p n x y=quotientHess a p n y x := by
  revert x y
  rw [Submodule.Quotient.forall]
  intro h
  rw [Submodule.Quotient.forall]
  intro g
  exact logHess_symm p h g

theorem quotient_ker (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (n : matrix A B K≠0) (x : Dir m r) :
    Submodule.Quotient.mk x ∈ LinearMap.ker (quotientHess a p n) ↔
      (∃ c : ℂ, speed A B K x=c • matrix A B K) ∧ incidenceSpeed (U-matrix A B K) A B x=0 := by
  rw [← log_kernel a p n,LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.ext_iff,
    LinearMap.ext_iff,Submodule.Quotient.forall]
  rfl

end SP03.Series.Flags.Bridge
end
