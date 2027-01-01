module

public import MF31.ExtDef

@[expose] public section
namespace MF31.Cube
open Matrix
noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem Extends.sim {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (h : Extends B) (S : Matrix ι κ ℝ) (T : Matrix κ ι ℝ)
    (hst : S*T = 1) (hts : T*S = 1) (he : T*A*S = B) : Extends A := by
  subst B
  obtain ⟨W,hw,he,hu⟩ := h
  refine ⟨fun a b c s => S * W a b c s * T,
    (continuous_const.matrix_mul hw).matrix_mul continuous_const,?_,?_⟩
  · intro a b c; dsimp only
    rw [he]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.mul_assoc, hst]
    simp only [← Matrix.mul_assoc,hst,Matrix.one_mul]
  intro a b c s ha hb hc hs hp hed; dsimp only
  have hW := hu a b c s ha hb hc hs hp hed
  rw [← Matrix.isUnit_iff_isUnit_det] at hW
  obtain ⟨V,hv,hv'⟩ := isUnit_iff_exists.mp hW
  rw [← Matrix.isUnit_iff_isUnit_det]
  apply isUnit_iff_exists.mpr
  refine ⟨S * V * T,?_,?_⟩
  · simp only [Matrix.mul_assoc,show T * (S * (V * T)) = V * T by rw [← Matrix.mul_assoc,hts,Matrix.one_mul]]
    rw [← Matrix.mul_assoc _ V,hv,Matrix.one_mul,hst]
  · simp only [Matrix.mul_assoc,show T * (S * (W a b c s * T)) = W a b c s * T by rw [← Matrix.mul_assoc,hts,Matrix.one_mul]]
    rw [← Matrix.mul_assoc _ (W a b c s),hv',Matrix.one_mul,hst]

theorem Extends.blocks {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (ha : Extends A) (hb : Extends B) (U : Matrix ι κ ℝ) :
    Extends (fromBlocks A U 0 B) := by
  obtain ⟨X,hx,xe,xu⟩ := ha
  obtain ⟨Y,hy,ye,yu⟩ := hb
  refine ⟨fun a b c s => fromBlocks (X a b c s) (b • U + c • (A*U+U*B)) 0 (Y a b c s),?_,?_,?_⟩
  · apply continuous_matrix
    intro i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
        Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> fun_prop
  · intro a b c; dsimp only
    rw [xe,ye]
    conv_rhs => rw [← fromBlocks_one (l:=ι) (m:=κ)]
    simp only [fromBlocks_multiply,fromBlocks_smul,fromBlocks_add,smul_zero,zero_add,add_zero,
      Matrix.mul_zero,Matrix.zero_mul]
  · intro a b c s h₁ h₂ h₃ h₄ hp he; dsimp only
    rw [det_fromBlocks_zero₂₁]
    exact (xu _ _ _ _ h₁ h₂ h₃ h₄ hp he).mul (yu _ _ _ _ h₁ h₂ h₃ h₄ hp he)

theorem Extends.relabel {A : Matrix ι ι ℝ} (h : Extends A) (e : κ ≃ ι) :
    Extends (A.submatrix e e) := by
  obtain ⟨W,hw,he,hu⟩ := h
  refine ⟨fun a b c s => (W a b c s).submatrix e e,?_,?_,?_⟩
  · apply continuous_matrix
    intro i j
    simp only [submatrix_apply]; fun_prop
  · intro a b c; dsimp only
    rw [he,submatrix_mul_equiv]
    ext i j
    simp [Matrix.one_apply]
  · intro a b c s ha hb hc hs hp hed; dsimp only
    rw [det_submatrix_equiv_self]
    exact hu a b c s ha hb hc hs hp hed

end
end MF31.Cube
