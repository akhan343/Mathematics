module

public import RA17.Six.Factor

/-!
# A skew trace identity for principal minors

The identity also holds for singular two-column factors. It avoids introducing
a basis on a moving complex plane.
-/
@[expose] public section
noncomputable section

namespace RA17.Six
open Matrix Complex
open scoped ComplexConjugate

abbrev Pair := Matrix (Fin 2) (Fin 2) ℂ

def skew (B : Pair) : ℂ := B 0 1 - B 1 0

lemma skew_det (U V : Pair) (hh : (U * Vᴴ).IsHermitian) :
    skew (U * Vᵀ) * conj (U * Vᵀ).det +
      conj (skew (U * Vᵀ)) * (U * Vᴴ).det = 0 := by
  let L := U.adjugate * V
  have he := hh.eq.symm
  rw [conjTranspose_mul, conjTranspose_conjTranspose] at he
  have h1 : U.det • Lᴴ = conj U.det • L := by
    have e := congrArg (fun Z => U.adjugate * Z * U.adjugateᴴ) he
    change U.adjugate * (U * Vᴴ) * U.adjugateᴴ =
      U.adjugate * (V * Uᴴ) * U.adjugateᴴ at e
    rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, ← conjTranspose_mul, ← Matrix.mul_assoc _ V,
      Matrix.mul_assoc _ Uᴴ, ← conjTranspose_mul, adjugate_mul, conjTranspose_smul,
      conjTranspose_one, Matrix.mul_smul, Matrix.mul_one, Complex.star_def] at e
    exact e
  have h2 : L 0 1 - L 1 0 = -(skew (U * Vᵀ)) := by
    simp [L,skew,Matrix.mul_apply,Fin.sum_univ_two,adjugate_fin_two,vecMul,dotProduct]
    ring
  have e1 := congrArg (fun M : Pair => M 0 1 - M 1 0) h1
  simp only [Matrix.smul_apply,smul_eq_mul,conjTranspose_apply,Complex.star_def] at e1
  have e2 : skew (U * Vᵀ) * conj U.det +
      conj (skew (U * Vᵀ)) * U.det = 0 := by
    rw [← neg_neg (skew (U * Vᵀ)), ← h2, map_neg, map_sub]
    linear_combination e1
  rw [det_mul,det_mul,det_conjTranspose,det_transpose,map_mul,Complex.star_def]
  linear_combination conj V.det * e2

/-- Determinants vanish together. This also covers charts with symmetric
antilinear block and zero determinant. -/
lemma zero_det (U V : Pair) (hb : (U * Vᵀ).det = 0) : (U * Vᴴ).det = 0 := by
  simpa [det_mul, det_conjTranspose, det_transpose, mul_eq_zero] using hb

def principal (M : CMat) (i j : Fin 3) : Pair := M.submatrix ![i,j] ![i,j]

theorem pair_factor {A B : CMat} {U V : CCols} (ha : A = U * Vᴴ)
    (hb : B = U * Vᵀ) (i j : Fin 3) :
    ∃ L R : Pair, principal A i j = L * Rᴴ ∧ principal B i j = L * Rᵀ := by
  refine ⟨U.submatrix ![i,j] id,V.submatrix ![i,j] id,?_,?_⟩
  · rw [principal,ha,conjTranspose_submatrix]
    exact Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id
  · rw [principal,hb,transpose_submatrix]
    exact Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id

/-- Either the principal minor vanishes, or it is a negative real
multiple of a square whose root is half the skew difference up to sign. -/
def Chart (B : Pair) : Prop := B.det = 0 ∨
  ∃ (t : ℂ) (d : ℝ), 0 < d ∧ skew B = 2*t ∧ B.det = -(d:ℂ)*t^2

theorem chart_nonneg {A B : Pair} {L R : Pair} (hA : A = L * Rᴴ) (hB : B = L * Rᵀ)
    (hh : A.IsHermitian) (hc : Chart B) : 0 ≤ A.det.re := by
  have hz : B.det = 0 → A.det = 0 := by rw [hA,hB]; exact zero_det L R
  rcases hc with h | ⟨t,d,hd,hs,he⟩
  · simp [hz h]
  by_cases ht : t = 0
  · have : B.det = 0 := by simp [he,ht]
    simp [hz this]
  have hm := skew_det L R (hA ▸ hh)
  rw [← hA, ← hB, hs, he, map_mul, map_mul, map_neg, map_pow, conj_ofReal] at hm
  have he' : A.det = (d:ℂ) * (normSq t:ℂ) := by
    apply mul_left_cancel₀ (show 2 * conj t ≠ 0 by simp [ht])
    rw [← Complex.mul_conj]
    rw [map_ofNat] at hm
    linear_combination hm
  rw [he', ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg hd.le (normSq_nonneg _)

theorem chart_principal {A B : CMat} {U V : CCols} (ha : A = U * Vᴴ)
    (hb : B = U * Vᵀ) (hh : A.IsHermitian) {i j : Fin 3}
    (hc : Chart (principal B i j)) :
    0 ≤ (principal A i j).det.re := by
  obtain ⟨L,R,hL,hR⟩ := pair_factor ha hb i j
  exact chart_nonneg hL hR (hh.submatrix _) hc

#print axioms skew_det
#print axioms chart_principal

end RA17.Six
