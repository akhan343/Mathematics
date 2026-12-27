module
public import RA18.FlagVarNewton
@[expose] public section

/-! Unit-row directions for a general real Gram factor. -/
noncomputable section
open Matrix Finset
namespace RA18.Volume.FlagVar

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

def d (A : Frame ι r) (i : ι) := A i ⬝ᵥ A i
def dbl (A : Frame ι r) (i j : ι) := d A i * d A j - (A i ⬝ᵥ A j)^2
def prob (A : Frame ι r) (i : ι) := d A i / ej A 1

omit [Fintype ι] [DecidableEq ι] in
theorem d_nn (A : Frame ι r) (i : ι) : 0 ≤ d A i := by
  simp only [d,dotProduct,← sq]
  positivity

theorem d_sum (A : Frame ι r) : ∑ i, d A i = ej A 1 := by
  rw [← (moments A).1]
  simp only [realGram,trace_sum,trace_vecMulVec,d]

theorem prob_sum (A : Frame ι r) (h : 0 < ej A 1) : ∑ i, prob A i = 1 := by
  unfold prob
  rw [← sum_div,d_sum,div_self h.ne']

omit [Fintype ι] [DecidableEq ι] in
theorem polar {x : Fin r → ℝ} (hr : 0 < r) :
    ∃ u : Fin r → ℝ, u ⬝ᵥ u = 1 ∧ ∀ j, Real.sqrt (x ⬝ᵥ x) * u j = x j := by
  by_cases h : x ⬝ᵥ x = 0
  · let i : Fin r := ⟨0,hr⟩
    refine ⟨Pi.single i (1 : ℝ),by simp,?_⟩
    have hx : x = 0 := dotProduct_self_eq_zero.mp h
    intro j
    simp [hx]
  let a := Real.sqrt (x ⬝ᵥ x)
  have hn : 0 ≤ x ⬝ᵥ x := by simp only [dotProduct,← sq]; positivity
  have hp : a ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne hn (Ne.symm h))).ne'
  have ha : a^2 = x ⬝ᵥ x := Real.sq_sqrt hn
  refine ⟨a⁻¹ • x,?_,?_⟩
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← ha]
    field_simp
  exact fun j => mul_inv_cancel_left₀ hp _

theorem normalized (A : Frame ι r) (hr : 0 < r) :
    ∃ u : ι → Fin r → ℝ, (∀ i, u i ⬝ᵥ u i = 1) ∧
      cov (prob A) u = (ej A 1)⁻¹ • realGram A univ ∧
      ∀ i j, d A i*d A j*(1-test u i j) = 2*dbl A i j := by
  choose u hu hs using fun i => polar (x := A i) hr
  refine ⟨u,hu,?_,?_⟩
  · unfold cov realGram
    rw [Finset.smul_sum]
    refine sum_congr rfl fun i _ => ?_
    ext a b : 1
    simp only [Matrix.smul_apply,vecMulVec_apply,smul_eq_mul,prob,div_eq_mul_inv]
    rw [← hs i a,← hs i b]
    have hsq : Real.sqrt (A i ⬝ᵥ A i) ^ 2 = d A i := Real.sq_sqrt (d_nn A i)
    linear_combination -(ej A 1)⁻¹ * u i a * u i b * hsq
  · intro i j
    have hdot : A i ⬝ᵥ A j = Real.sqrt (d A i) * Real.sqrt (d A j) * (u i ⬝ᵥ u j) := by
      rw [dotProduct,dotProduct,Finset.mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [← hs i a,← hs j a]; unfold d; ring
    rw [test,dbl,hdot,mul_pow,mul_pow,Real.sq_sqrt (d_nn A i),Real.sq_sqrt (d_nn A j)]
    ring

def scalarGap (a b c e : ℝ) :=
  let x := 1 - b/a^2
  let y := b^2/(8*a^4) - c/(9*a^3) + e/(144*a^4)
  19 * (x^2+8/3*y) - (1+18*x)

theorem scalarGap_eq (A : Frame ι r) (ha : 0 < ej A 1) :
    gap ((ej A 1)⁻¹ • realGram A univ) =
      scalarGap (ej A 1) (4*ej A 2) (36*ej A 3) (576*ej A 4) := by
  obtain ⟨_,h2,h4⟩ := moments A
  have h4' : (realGram A univ ^ 4).trace = (realGram A univ ^ 2).trace ^ 2 - (2 * ej A 2 ^ 2 - 4 * ej A 1 * ej A 3 + 4 * ej A 4) := by linarith
  rw [gap,smul_pow,smul_pow,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,
    h4',h2]
  unfold scalarGap
  field_simp
  ring

#print axioms normalized
#print axioms scalarGap_eq
end RA18.Volume.FlagVar
