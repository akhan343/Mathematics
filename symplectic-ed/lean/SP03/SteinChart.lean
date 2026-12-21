module
public import SP03.SteinBasis

/-! Block coordinates on the big cell of the symplectic group. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

def chart (A S T : Sq m) : ComplexMat m := fromBlocks A (A*S) (T*A) (T*A*S+A⁻¹ᵀ)
variable {A B K F S T : Sq m}

theorem it_mul (h : IsUnit A.det) : A⁻¹ᵀ * Aᵀ=1 := by
  rw [← transpose_mul,mul_nonsing_inv _ h,transpose_one]
theorem mul_it (h : IsUnit A.det) : Aᵀ * A⁻¹ᵀ=1 := by
  rw [← transpose_mul,nonsing_inv_mul _ h,transpose_one]

theorem sp_prod {G R : ComplexMat m} (g : Sp G) (r : Sp R) : Sp (G*R) := by
  rw [Sp,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Rᵀ,
    Matrix.mul_assoc Rᵀ,show Gᵀ * std m ℂ * G = _ from g]
  exact r

theorem chart_sp (h : IsUnit A.det) (s : Sᵀ=S) (t : Tᵀ=T) : Sp (chart A S T) := by
  have a : Sp (fromBlocks 1 0 T 1) := by
    simp [Sp,std_blocks,fromBlocks_transpose,fromBlocks_multiply,t]
  have b : Sp (halves A A⁻¹ᵀ) := by
    simp [Sp,halves,std_blocks,fromBlocks_transpose,fromBlocks_multiply,mul_it h,nonsing_inv_mul _ h]
  have c : Sp (fromBlocks 1 S 0 1) := by
    simp [Sp,std_blocks,fromBlocks_transpose,fromBlocks_multiply,s]
  simpa [halves,chart,fromBlocks_multiply] using sp_prod (sp_prod a b) c

theorem extract_blocks (h : IsUnit A.det) (g : Sp (fromBlocks A B K F)) :
    (A⁻¹*B)ᵀ=A⁻¹*B ∧ (K*A⁻¹)ᵀ=K*A⁻¹ ∧
    fromBlocks A B K F = chart A (A⁻¹*B) (K*A⁻¹) := by
  have r := sp_reverse g
  simp [Sp,std_blocks,fromBlocks_transpose,fromBlocks_multiply] at g r
  have e : A*Bᵀ=B*Aᵀ := by grind
  have f : Aᵀ*K=Kᵀ*A := by grind
  have j : Aᵀ*F=Kᵀ*B+1 := by
    obtain ⟨_,j,_⟩ := g
    linear_combination (norm:=abel) j
  have s : (A⁻¹*B)ᵀ=A⁻¹*B := by
    have p := congrArg (fun M => A⁻¹*M*A⁻¹ᵀ) e
    rwa [← Matrix.mul_assoc,nonsing_inv_mul _ h,Matrix.one_mul,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ Aᵀ,mul_it h,Matrix.mul_one,← transpose_mul] at p
  have t : (K*A⁻¹)ᵀ=K*A⁻¹ := by
    have p := congrArg (fun M => A⁻¹ᵀ*M*A⁻¹) f
    rw [← Matrix.mul_assoc,it_mul h,Matrix.one_mul,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ A,mul_nonsing_inv _ h,Matrix.mul_one,← transpose_mul] at p
    exact p.symm
  refine ⟨s,t,?_⟩
  rw [chart,← Matrix.mul_assoc,mul_nonsing_inv _ h,Matrix.one_mul,
    Matrix.mul_assoc K,nonsing_inv_mul _ h,Matrix.mul_one,← Matrix.mul_assoc K,← t,
    transpose_mul,Matrix.mul_assoc _ Kᵀ]
  have w := congrArg (A⁻¹ᵀ * ·) j
  rw [← Matrix.mul_assoc,it_mul h,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one] at w
  rw [w]

theorem extract {X : ComplexMat m} (h : IsUnit X.toBlocks₁₁.det) (g : Sp X) :
    ∃ S T, Sᵀ=S ∧ Tᵀ=T ∧ X=chart X.toBlocks₁₁ S T := by
  obtain ⟨s,t,e⟩ := extract_blocks (B:=X.toBlocks₁₂) (K:=X.toBlocks₂₁) (F:=X.toBlocks₂₂)
    h (by rwa [fromBlocks_toBlocks])
  rw [fromBlocks_toBlocks] at e
  exact ⟨_,_,s,t,e⟩
end SP03.Stein
