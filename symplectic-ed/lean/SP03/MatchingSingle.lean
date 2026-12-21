module
public import SP03.MatchingBlock

/-! Four mobile one-coordinate solutions at the same independent diagonal data. -/
@[expose] public section
noncomputable section
namespace SP03.Matching
open Matrix
variable {m n : ℕ}

open Polynomial RankOne
def singlePoly (d : Idx 1 → ℂ) : ℂ[X] := X^4 - C (d l)*X^3 + C (d r)*X - 1

def onePoint (z : ℂ) : ComplexMat 1 := fromBlocks !![z] 0 0 !![z⁻¹]

variable {d : Idx 1 → ℂ} {z : ℂ}
theorem single_eval (d : Idx 1 → ℂ) (z : ℂ) :
    (singlePoly d).eval z = z^4-d l*z^3+d r*z-1 := by simp [singlePoly]

theorem single_ne (h : (singlePoly d).eval z=0) : z ≠ 0 := by
  rintro rfl
  simp [single_eval] at h

theorem slope (D : Derivation ℚ ℂ ℂ) (h : (singlePoly d).eval z=0) :
    (derivative (singlePoly d)).eval z * D z = z^3*D (d l)-z*D (d r) := by
  rw [single_eval] at h
  have p := congrArg D h
  simp only [map_add,map_sub,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.map_one_eq_zero,map_zero,smul_eq_mul,nsmul_eq_mul] at p
  norm_num at p
  simp [singlePoly]
  linear_combination p

theorem single_simple (a : AlgebraicIndependent ℚ d) (h : (singlePoly d).eval z=0) :
    (derivative (singlePoly d)).eval z ≠ 0 := by
  obtain ⟨D,e⟩ := independent_free a (Sum.elim (fun _ => 0) (fun _ => 1))
  intro g
  have t := slope D h
  rw [g,e,e] at t
  exact single_ne h (by simpa [l,r] using t.symm)

theorem single_four (a : AlgebraicIndependent ℚ d) :
    Nonempty ({z : ℂ // (singlePoly d).eval z=0} ≃ Fin 4) := by
  classical
  have s : (singlePoly d).Separable := by
    rw [separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    exact fun z => or_iff_not_imp_left.mpr (fun e => single_simple a (not_not.mp e))
  have q : (singlePoly d).natDegree=4 := by unfold singlePoly; compute_degree!
  have ne : singlePoly d ≠ 0 := by intro h; simp [h] at q
  have eq : (singlePoly d).roots.toFinset.card = 4 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots s),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, q]
  refine ⟨Equiv.trans (Equiv.subtypeEquiv (Equiv.refl ℂ) ?_) (Finset.equivFinOfCardEq eq)⟩
  intro t
  simp [mem_roots ne, IsRoot.def]

theorem single_good (a : AlgebraicIndependent ℚ d) (h : (singlePoly d).eval z=0) :
    Good d (onePoint z) ∧ Mobile (onePoint z) := by
  have ne := single_ne h
  let w : Idx 1 → ℂ := Sum.elim (fun _ => -z⁻¹) (fun _ => -z)
  have g : diagonal w = std 1 ℂ * onePoint z * std 1 ℂ := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [w,Matrix.mul_apply,std_blocks,onePoint,Fin.eq_zero]
  obtain ⟨D,e⟩ := independent_free a w
  have dz : D z=0 := by
    have t := slope D h
    rw [e,e,show w l= -z⁻¹ from rfl,show w r= -z from rfl] at t
    have u : z^3 * -z⁻¹ - z * -z = 0 := by field_simp; ring
    exact (mul_eq_zero.mp (t.trans u)).resolve_left (single_simple a h)
  have di : D z⁻¹=0 := by
    have b := congrArg D (mul_inv_cancel₀ ne)
    rw [Derivation.leibniz,dz,smul_eq_mul,smul_zero,add_zero,Derivation.map_one_eq_zero] at b
    exact (mul_eq_zero.mp b).resolve_left ne
  have c : critical (diagonal d) (onePoint z) := by
    have eq : (d l-z)*z=(d r-z⁻¹)*z⁻¹ := by
      rw [single_eval] at h
      field_simp
      linear_combination -h
    rw [polynomial_system,Sp,skew]
    constructor <;> ext i j <;> rcases i with i|i <;> rcases j with j|j <;>
      simp [residual,onePoint,std_blocks,Matrix.mul_apply,Fin.eq_zero,ne]
    all_goals simp [l,r] at eq; first | linear_combination eq | linear_combination -eq
  refine ⟨⟨c,shift_injective c.1 (D:=D) ⟨?_,?_⟩⟩,w,?_,?_,?_⟩
  · rw [md_diag,show D ∘ d = w from funext e,g]
  · ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [md,onePoint,dz,di,Fin.eq_zero]
  · rintro (i|i) <;> simp [w,ne]
  · rw [g,transpose_mul,transpose_mul,std_transpose,mul_neg,neg_mul_neg,
      Matrix.mul_assoc (std 1 ℂ) ((onePoint z)ᵀ * std 1 ℂ) (onePoint z),
      show (onePoint z)ᵀ * std 1 ℂ * onePoint z = _ from c.1,std_square,neg_mul,one_mul]
    simp [skew]
  · rintro δ e (i|i)
    · exact (map_neg δ _).trans (by rw [show δ (z⁻¹)=0 from
        congrArg (fun H : ComplexMat 1 => H r r) e,neg_zero])
    · exact (map_neg δ _).trans (by rw [show δ z=0 from
        congrArg (fun H : ComplexMat 1 => H l l) e,neg_zero])

theorem singles (a : AlgebraicIndependent ℚ d) :
    ∃ X : Fin 4 → ComplexMat 1, Function.Injective X ∧ ∀ i, Good d (X i) ∧ Mobile (X i) := by
  obtain ⟨e⟩ := single_four a
  refine ⟨fun i => onePoint (e.symm i),?_,fun i => single_good a (e.symm i).property⟩
  intro i j h
  exact e.symm.injective (Subtype.ext (congrArg (fun H : ComplexMat 1 => H l l) h))

end SP03.Matching
