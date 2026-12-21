module
public import SP03.SteinGuard

/-! Inverse maps on the entire generic critical set. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

def leftBlock (U : ComplexMat m) := (split U).toBlocks₁₁
def bBlock (U : ComplexMat m) := (leftBlock U)⁻¹ * (split U).toBlocks₁₂
def cBlock (U : ComplexMat m) := (leftBlock U)ᵀ * (split U).toBlocks₂₁
def dBlock (U : ComplexMat m) := (leftBlock U)ᵀ * (split U).toBlocks₂₂
def forward (U X : ComplexMat m) := normalizer (leftBlock U) * split X
def backward (U Y : ComplexMat m) := original (halves (leftBlock U) (leftBlock U)⁻¹ᵀ * Y)
def parameter (U X : ComplexMat m) := variableC (forward U X).toBlocks₁₁
def recover (U : ComplexMat m) (C : Sq m) :=
  backward U (chart (lead C) (first (bBlock U) C) (second (cBlock U) C))
abbrev Fiber (b c d : Sq m) := {C // Omega C ∧ psi b c C=d}

variable {U X : ComplexMat m}

theorem forward_lead (U X : ComplexMat m) :
    (forward U X).toBlocks₁₁ = (leftBlock U)⁻¹ * (split X).toBlocks₁₁ := by
  rw [forward,normalizer,halves,← fromBlocks_toBlocks (split X)]
  simp [fromBlocks_multiply]

theorem fwd_back (h : IsUnit (leftBlock U).det) (Y : ComplexMat m) :
    forward U (backward U Y)=Y := by
  rw [forward,backward,split_original,← Matrix.mul_assoc,normalizer,halves,halves]
  simp [fromBlocks_multiply,nonsing_inv_mul _ h,mul_it h,fromBlocks_one]

theorem back_fwd (h : IsUnit (leftBlock U).det) (X : ComplexMat m) :
    backward U (forward U X)=X := by
  rw [backward,forward,← Matrix.mul_assoc,normalizer,halves,halves]
  simp [fromBlocks_multiply,mul_nonsing_inv _ h,it_mul h,fromBlocks_one,original_split]

theorem fwd_data (h : IsUnit (leftBlock U).det) :
    forward U U=unitData (bBlock U) (cBlock U) (dBlock U) := by
  have w := normalize_data h (split U).toBlocks₁₂ (split U).toBlocks₂₁ (split U).toBlocks₂₂
  unfold leftBlock at w
  rw [fromBlocks_toBlocks] at w
  exact w

theorem fwd_critical (h : IsUnit (leftBlock U).det) :
    critical U X ↔ Critical (unitData (bBlock U) (cBlock U) (dBlock U)) (forward U X) := by
  rw [← fwd_data h,forward,forward,normalize h,split_critical]

theorem inverse_on_fiber (h : IsUnit (leftBlock U).det) {C : Sq m} (o : Omega C)
    (v : psi (bBlock U) (cBlock U) C=dBlock U) :
    critical U (recover U C) ∧ parameter U (recover U C)=C := by
  rw [fwd_critical h,parameter,recover,fwd_back h]
  exact ⟨(normalized_iff o _ _ _ _ rfl).2 ⟨v,rfl⟩,var_lead C⟩

theorem inverse_on_critical (a : AlgebraicIndependent ℚ (flat U)) (c : critical U X) :
    (Omega (parameter U X) ∧ psi (bBlock U) (cBlock U) (parameter U X)=dBlock U) ∧
    recover U (parameter U X)=X := by
  obtain ⟨h,r⟩ := generic_guard a c
  have o : Omega (parameter U X) := by rwa [parameter,forward_lead]
  obtain ⟨v,t⟩ := (normalized_iff o _ _ _ _ (lead_var _).symm).mp ((fwd_critical h).mp c)
  refine ⟨⟨o,v⟩,?_⟩
  rw [recover,← t,back_fwd h]

theorem leading_unit (a : AlgebraicIndependent ℚ (flat U)) : IsUnit (leftBlock U).det := by
  obtain ⟨e⟩ := independent_count a
  have p : 0 < edDegree m := by
    rw [← eliminant_degree]
    exact (eliminant_irreducible m).natDegree_pos
  exact (generic_guard a (e.symm ⟨0,p⟩).property).1

def fiberEquiv (a : AlgebraicIndependent ℚ (flat U)) :
    {X // critical U X} ≃ Fiber (bBlock U) (cBlock U) (dBlock U) where
  toFun X := ⟨parameter U X.val,(inverse_on_critical a X.property).1⟩
  invFun C := ⟨recover U C.val,(inverse_on_fiber (leading_unit a) C.property.1 C.property.2).1⟩
  left_inv X := Subtype.ext (inverse_on_critical a X.property).2
  right_inv C := Subtype.ext (inverse_on_fiber (leading_unit a) C.property.1 C.property.2).2

theorem fiber_count (a : AlgebraicIndependent ℚ (flat U)) :
    Nonempty (Fiber (bBlock U) (cBlock U) (dBlock U) ≃ Fin (edDegree m)) := by
  obtain ⟨e⟩ := independent_count a
  exact ⟨(fiberEquiv a).symm.trans e⟩

end SP03.Stein
