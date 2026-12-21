module
public import SP03.GeoBridgeQuotient
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Identification of the Hessian cokernel with the dual of the fixed-tensor incidence tangent, after frame and radial quotients. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags.Bridge
open Matrix Gauge
variable {m r : ℕ} {U Z W : ComplexMat m} {A B : Tall m r ℂ} {K : Sq r ℂ}

def pairVariation (W : ComplexMat m) (A B : Tall m r ℂ) :
    Dir m r →ₗ[ℂ] Sq r ℂ where
  toFun := incidenceSpeed W A B
  map_add' x y := by
    simp only [incidenceSpeed,Prod.fst_add,Prod.snd_add,Submodule.coe_add,
      Matrix.add_mul,Matrix.mul_add,transpose_add]
    abel
  map_smul' c x := by
    simp [incidenceSpeed,smul_add]

/-- Push forward the simultaneous linearizations of the two fiber equations
AKBᵀ = Z and Aᵀ(U-Z)B = 0 for fixed Z = AKBᵀ at the starting point. -/
def fiberTangent (U : ComplexMat m) (A B : Tall m r ℂ) (K : Sq r ℂ) :
    Submodule ℂ (Tangent A B K) :=
  (LinearMap.ker (velocity A B K) ⊓ LinearMap.ker (pairVariation (U-matrix A B K) A B)).map
    (trivialMotion A B K).mkQ

theorem trim_quot (x : Dir m r) (c : ℂ) :
    (trivialMotion A B K).mkQ (trim K x c) = (trivialMotion A B K).mkQ x := by
  have w : slot K ∈ trivialMotion A B K := by
    exact ⟨0,0,by simp [slot],by simp [slot],1,by rw [speed_slot,one_smul]⟩
  have h : (trivialMotion A B K).mkQ (slot K)=0 :=
    LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact w)
  rw [trim,map_sub,map_smul,h,smul_zero,sub_zero]

theorem clean (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (n : matrix A B K≠0) :
    LinearMap.ker (quotientHess a p n) = fiberTangent U A B K := by
  apply le_antisymm
  · change ∀ x : Tangent A B K, x ∈ _ → x ∈ _
    rw [Submodule.Quotient.forall]
    intro x h
    obtain ⟨⟨c,e⟩,v⟩ := (quotient_ker a p n x).mp h
    apply Submodule.mem_map.mpr
    refine ⟨trim K x c,Submodule.mem_inf.mpr ⟨?_,?_⟩,trim_quot x c⟩
    · apply LinearMap.mem_ker.mpr
      change speed A B K (trim K x c)=0
      rw [speed_trim,e,sub_self]
    apply LinearMap.mem_ker.mpr
    change incidenceSpeed _ _ _ (trim K x c)=0
    rw [inc_trim,v]
  intro x h
  obtain ⟨y,w,rfl⟩ := Submodule.mem_map.mp h
  obtain ⟨u,v⟩ := Submodule.mem_inf.mp w
  exact (quotient_ker a p n y).mpr
    ⟨⟨0,by rw [zero_smul]; exact LinearMap.mem_ker.mp u⟩,LinearMap.mem_ker.mp v⟩

theorem symmetric_image {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] Module.Dual ℂ V) (s : ∀ v w, f v w = f w v) :
    LinearMap.range f=(LinearMap.ker f).dualAnnihilator := by
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact ⟨Module.evalEquiv ℂ V v,LinearMap.ext fun w => s w v⟩
  rintro _ ⟨v,rfl⟩
  obtain ⟨u,rfl⟩ := (Module.evalEquiv ℂ V).surjective v
  exact ⟨u,LinearMap.ext fun w => s u w⟩

theorem annihilator (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (n : matrix A B K≠0) :
    LinearMap.range (quotientHess a p n)=(fiberTangent U A B K).dualAnnihilator := by
  rw [symmetric_image _ (quotient_symm a p n),clean a p n]

def excess (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (n : matrix A B K≠0) :
    (Module.Dual ℂ (Tangent A B K) ⧸ LinearMap.range (quotientHess a p n)) ≃ₗ[ℂ]
       Module.Dual ℂ (fiberTangent U A B K) :=
  (Submodule.quotEquivOfEq _ _ (annihilator a p n)).trans
    (Subspace.quotAnnihilatorEquiv _)

theorem excess_apply (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (n : matrix A B K≠0) (φ : Module.Dual ℂ (Tangent A B K)) (v : fiberTangent U A B K) :
    excess a p n (Submodule.Quotient.mk φ) v = φ v := rfl

end SP03.Series.Flags.Bridge
end
