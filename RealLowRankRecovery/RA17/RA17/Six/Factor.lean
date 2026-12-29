module

public import RA17.Recovery
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic

/-!
# A two-column factorization for low real rank

We work on ℂ³ as a real space of dimension six. When the associated
real-linear map has rank at most two, the linear and antilinear parts
factor simultaneously through two complex columns.
-/
@[expose] public section
noncomputable section

namespace RA17.Six

open Matrix Complex
open scoped ComplexConjugate ComplexOrder

abbrev CMat := Matrix (Fin 3) (Fin 3) ℂ
abbrev CCols := Matrix (Fin 3) (Fin 2) ℂ
abbrev CVec := Fin 3 → ℂ

def perm : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv

/-- Real parts come first, then imaginary parts. -/
def realForm (A B : CMat) : Mat 6 :=
  (Matrix.fromBlocks ((A+B).map Complex.re) ((B-A).map Complex.im)
    ((A+B).map Complex.im) ((A-B).map Complex.re)).submatrix perm.symm perm.symm

theorem realForm_add (A B C D : CMat) :
    realForm (A+C) (B+D) = realForm A B + realForm C D := by
  ext i j
  obtain ⟨i,rfl⟩ := perm.surjective i
  obtain ⟨j,rfl⟩ := perm.surjective j
  cases i <;> cases j <;> simp [realForm] <;> ring

theorem realForm_smul (a : ℝ) (A B : CMat) :
    realForm (a • A) (a • B) = a • realForm A B := by
  ext i j
  obtain ⟨i,rfl⟩ := perm.surjective i
  obtain ⟨j,rfl⟩ := perm.surjective j
  cases i <;> cases j <;> simp [realForm] <;> ring

theorem factor {A B : CMat} (h : (realForm A B).rank ≤ 2) :
    ∃ U V : CCols, A = U * Vᴴ ∧ B = U * Vᵀ := by
  obtain ⟨L,R,hLR⟩ := (rank_le_iff _).mp h
  let U : CCols := Matrix.of fun i k =>
    ⟨L (perm (.inl i)) k,L (perm (.inr i)) k⟩
  let V : CCols := Matrix.of fun i k =>
    ⟨R k (perm (.inl i)) / 2,R k (perm (.inr i)) / 2⟩
  have hh (i j : Fin 3) : A i j = (U * Vᴴ) i j ∧ B i j = (U * Vᵀ) i j := by
    have a := congrArg (fun M => M (perm (.inl i)) (perm (.inl j))) hLR
    have b := congrArg (fun M => M (perm (.inr i)) (perm (.inl j))) hLR
    have c := congrArg (fun M => M (perm (.inl i)) (perm (.inr j))) hLR
    have d := congrArg (fun M => M (perm (.inr i)) (perm (.inr j))) hLR
    simp [realForm, Matrix.mul_apply, Fin.sum_univ_two] at a b c d
    constructor <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, U, V] <;>
      linarith
  exact ⟨U,V,Matrix.ext fun i j => (hh i j).1,Matrix.ext fun i j => (hh i j).2⟩

lemma nontrivial_kernel {n : Type} [Fintype n] (M : Matrix n (Fin 3) ℂ)
    (hm : M.rank ≤ 2) : ∃ v : CVec, v ≠ 0 ∧ M *ᵥ v = 0 := by
  by_contra! h
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hn
    exact h v hn hv
  have he := M.rank_eq_card_iff_mulVec_injective.mpr hinj
  rw [Fintype.card_fin] at he
  omega

theorem shift_zero {H : CMat} {a : ℝ} (hh : H.IsHermitian)
    (hr : (H + ((a:ℂ)*I) • (1 : CMat)).rank ≤ 2) : a = 0 := by
  obtain ⟨v,hv,he⟩ := nontrivial_kernel _ hr
  have hh' := hh.star_dotProduct_mulVec_comm v v
  have hd := congrArg (fun x : CVec => star v ⬝ᵥ x) he
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct_zero] at hd
  have hc := congrArg star hd
  rw [star_add, hh', star_mul, ← Matrix.star_dotProduct] at hc
  simp only [Complex.star_def, map_zero, map_mul, Complex.conj_ofReal, Complex.conj_I] at hc
  have hn := (not_congr (dotProduct_star_self_eq_zero (v := v))).mpr hv
  have hz : (a:ℂ)*I*(star v ⬝ᵥ v) = 0 := by linear_combination (hd-hc)/2
  simpa [hn,I_ne_zero] using hz

lemma transpose_normal (U V : CCols) (h : (fromCols U V).rank ≤ 2) :
    ∃ v : CVec, v ≠ 0 ∧ Uᵀ *ᵥ v = 0 ∧ Vᵀ *ᵥ v = 0 := by
  obtain ⟨v,hv,he⟩ := nontrivial_kernel (fromCols U V)ᵀ (by rwa [rank_transpose])
  rw [transpose_fromCols, fromRows_mulVec] at he
  exact ⟨v,hv,funext fun i => congrFun he (.inl i),funext fun i => congrFun he (.inr i)⟩

/-- Hermitian symmetry makes the rows of [U,V] isotropic in four dimensions. -/
theorem common_kernel {U V : CCols} (hh : (U * Vᴴ).IsHermitian) :
    ∃ v : CVec, v ≠ 0 ∧ (U * Vᵀ) *ᵥ v = 0 ∧ (U * Vᵀ)ᵀ *ᵥ v = 0 := by
  have hm : fromCols U V * (fromCols V (-U))ᴴ = 0 := by
    have hc : (fromCols V (-U))ᴴ = fromRows Vᴴ (-Uᴴ) := by
      ext i j; cases i <;> simp
    have he := hh.eq
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at he
    rw [hc, fromCols_mul_fromRows, Matrix.mul_neg, he, add_neg_cancel]
  have hr := rank_add_rank_le_card_of_mul_eq_zero hm
  rw [rank_conjTranspose_of_field, Fintype.card_sum, Fintype.card_fin] at hr
  have hn : ∃ v : CVec, v ≠ 0 ∧ Uᵀ *ᵥ v = 0 ∧ Vᵀ *ᵥ v = 0 := by
    by_cases h : (fromCols U V).rank ≤ 2
    · exact transpose_normal U V h
    · obtain ⟨v,hv,h1,h2⟩ := transpose_normal V (-U) (by omega)
      rw [transpose_neg, neg_mulVec, neg_eq_zero] at h2
      exact ⟨v,hv,h2,h1⟩
  obtain ⟨v,hv,h1,h2⟩ := hn
  exact ⟨v,hv,by rw [← mulVec_mulVec,h2,mulVec_zero],
    by rw [transpose_mul,transpose_transpose,← mulVec_mulVec,h1,mulVec_zero]⟩

#print axioms factor
#print axioms shift_zero
#print axioms common_kernel

end RA17.Six
