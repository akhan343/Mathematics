module

public import MF31.Form
public import MF31.Spectral
public import TauCeti.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The scalar-plus-rank-two sector reduction

The finite determinant bound is isolated in `Arc.CutBound`. No choice of
Jordan basis or normality hypothesis is needed. We use the two-by-two
compression of a rank factorization, even when the given rank is smaller.
-/

@[expose] public section

namespace MF31
open Matrix Polynomial Arc
noncomputable section
namespace RankTwo

variable {n : ℕ}
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
local notation "MatN" => Matrix (Fin n) (Fin n) ℝ

/-- The version of the Sylvester determinant identity with a nonzero
scalar shift. It includes rectangular products with an empty side. -/
private theorem sylvester {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    (U : Matrix ι (Fin 2) K) (V : Matrix (Fin 2) ι K) {r : K} (hr : r ≠ 0) :
    (r • 1 + U * V).det * r ^ 2 = (r • 1 + V * U).det * r ^ Fintype.card ι := by
  have e₁ : r • (1 + (r⁻¹ • U) * V) = r • 1 + U * V := by
    rw [smul_add, Matrix.smul_mul, smul_inv_smul₀ hr]
  have e₂ : r • (1 + V * (r⁻¹ • U)) = r • 1 + V * U := by
    rw [smul_add, Matrix.mul_smul, smul_inv_smul₀ hr]
  rw [← e₁, ← e₂, det_smul, det_smul, det_one_add_mul_comm, Fintype.card_fin]
  ring

private theorem det2 {K : Type} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (r : K) :
    (r • 1 + M).det = r ^ 2 + r * M.trace + M.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

private theorem neg_shift_pos {A : MatN} (h : IsP A) {r : ℝ} (hr : r ≤ 0) :
    0 < (A - r • 1).det := by
  have he : A - r • 1 = (scalar (Fin n)) (-r) - -A := by
    rw [scalar_apply, ← smul_one_eq_diagonal, neg_smul, sub_neg_eq_add, add_comm, sub_eq_add_neg]
  rw [he, ← eval_charpoly, eval_eq_sum_range, charpoly_natDegree_eq_dim, Fintype.card_fin]
  apply Finset.sum_pos'
  · intro k hk
    exact mul_nonneg (Spectral.coeff_pos h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).le
      (pow_nonneg (neg_nonneg.mpr hr) k)
  · refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩
    simpa using Spectral.coeff_pos h 0 (Nat.zero_le _)

/-- If the given scalar is nonpositive, the shift is nonsingular. Then
the rank condition forces order at most two and we may choose scalar one. -/
private theorem positive_factor {A : MatN} (h : IsP A) {r : ℝ} (hr : (A - r • 1).rank ≤ 2) :
    ∃ t : ℝ, 0 < t ∧ ∃ U : Matrix (Fin n) (Fin 2) ℝ, ∃ V : Matrix (Fin 2) (Fin n) ℝ,
      A = t • 1 + U * V := by
  obtain ⟨t, ht, hl⟩ : ∃ t : ℝ, 0 < t ∧ (A - t • 1).rank ≤ 2 := by
    rcases lt_or_ge 0 r with hp | hp
    · exact ⟨r, hp, hr⟩
    · rw [rank_of_det_ne_zero (neg_shift_pos h hp).ne'] at hr
      exact ⟨1, one_pos, (rank_le_card_width _).trans hr⟩
  obtain ⟨U, V, he⟩ := Matrix.exists_eq_mul_of_rank_le _ hl
  exact ⟨t, ht, U, V, by rw [← he, add_sub_cancel]⟩

private theorem scalar_map (r : ℝ) :
    Complex.ofRealHom.mapMatrix (r • (1 : MatN)) = (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [h, RingHom.mapMatrix_apply]

private theorem spectral_det {A : MatN} {z : ℂ}
    (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) :
    (Complex.ofRealHom.mapMatrix A - z • 1).det = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, eval_charpoly,
    scalar_apply, ← smul_one_eq_diagonal] at hz
  rw [← neg_sub, Matrix.det_neg]
  change (-1 : ℂ) ^ _ * (z • 1 - A.map (algebraMap ℝ ℂ)).det = 0
  rw [hz, mul_zero]

private theorem nonreal {A : MatN} (h : IsP A) {z : ℂ}
    (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) (hx : z.re ≤ 0) :
    z.im ≠ 0 := by
  intro hy
  have h₀ := spectral_det hz
  have he := RingHom.map_det Complex.ofRealHom (A - z.re • 1)
  rw [map_sub, scalar_map, show (z.re : ℂ) = z by apply Complex.ext <;> simp [hy],
    h₀] at he
  exact (neg_shift_pos h hx).ne' (Complex.ofReal_eq_zero.mp he)

/-- A nonreal root of a monic real quadratic determines both coefficients. -/
private theorem pair_coeff {t d r : ℝ} {z : ℂ} (hz : z.im ≠ 0)
    (h : ((r : ℂ) - z) ^ 2 + ((r : ℂ) - z) * t + d = 0) :
    t = 2 * (z.re - r) ∧ d = (r - z.re) ^ 2 + z.im ^ 2 := by
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.zero_im] at hi hr
  have ht : t = 2 * (z.re - r) := by
    apply mul_right_cancel₀ hz
    linarith only [hi]
  rw [ht] at hr
  exact ⟨ht, by linarith only [hr]⟩

private theorem compressed {A : MatN} {r : ℝ} {z : ℂ}
    (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) (hy : z.im ≠ 0)
    {U : Matrix (Fin n) (Fin 2) ℝ} {V : Matrix (Fin 2) (Fin n) ℝ} (hf : A = r • 1 + U * V) :
    (V * U).trace = 2 * (z.re - r) ∧ (V * U).det = (r - z.re) ^ 2 + z.im ^ 2 := by
  have hne : (r : ℂ) - z ≠ 0 := by
    intro he
    exact hy (by simpa using congrArg Complex.im (sub_eq_zero.mp he).symm)
  have hh := spectral_det hz
  rw [hf, map_add, scalar_map, RingHom.mapMatrix_apply, Matrix.map_mul, add_sub_right_comm,
    ← sub_smul] at hh
  have hsy := sylvester (U.map Complex.ofRealHom) (V.map Complex.ofRealHom) hne
  rw [hh, zero_mul, eq_comm, mul_eq_zero] at hsy
  have h₂ := hsy.resolve_right (pow_ne_zero _ hne)
  rw [← Matrix.map_mul, ← RingHom.mapMatrix_apply, det2, ← RingHom.map_det] at h₂
  have htrace :
      (Complex.ofRealHom.mapMatrix (V * U)).trace = (((V * U).trace : ℝ) : ℂ) := by
    simp only [trace_fin_two, RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Complex.ofReal_add]
  rw [htrace] at h₂
  exact pair_coeff hy h₂

private def block (U : Matrix (Fin n) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin n) ℝ)
    (i : Fin n) : Two := Matrix.of fun j k => V j i * U i k

private theorem block_sum (U : Matrix (Fin n) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin n) ℝ) :
    ∑ i, block U V i = V * U := by
  ext j k
  simp only [Matrix.sum_apply, block, Matrix.of_apply, Matrix.mul_apply]

private theorem block_det (U : Matrix (Fin n) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin n) ℝ)
    (i : Fin n) : (block U V i).det = 0 := by
  simp only [block, det_fin_two, Matrix.of_apply]
  ring

private theorem block_pos {A : MatN} (h : IsP A) {r : ℝ} (hr : 0 < r)
    {U : Matrix (Fin n) (Fin 2) ℝ} {V : Matrix (Fin 2) (Fin n) ℝ}
    (hf : A = r • 1 + U * V) (S : Finset (Fin n)) :
    0 < r ^ 2 + r * (∑ i ∈ S, block U V i).trace + (∑ i ∈ S, block U V i).det := by
  let e : S → Fin n := Subtype.val
  let X := U.submatrix e id
  let Y := V.submatrix id e
  have hsum : ∑ i ∈ S, block U V i = Y * X := by
    rw [← Finset.sum_coe_sort]
    ext j k
    simp only [Matrix.sum_apply, block, Matrix.of_apply, Matrix.mul_apply, Y, X,
      Matrix.submatrix_apply, id_eq, e]
  have hmin : 0 < A.principalMinor S := by
    by_cases hS : S.Nonempty
    · exact h S hS
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Matrix.principalMinor_empty]
      exact zero_lt_one
  have hsub : A.submatrix e e = r • 1 + X * Y := by
    simp only [hf, Matrix.submatrix_add, Matrix.submatrix_smul, Pi.add_apply, Pi.smul_apply,
      Matrix.submatrix_one e (show Function.Injective e from Subtype.val_injective),
      Matrix.submatrix_mul U V e id e Function.bijective_id]
    rfl
  rw [principalMinor_def] at hmin
  rw [hsub] at hmin
  rw [hsum, ← det2]
  apply pos_of_mul_pos_left _ (pow_pos hr (Fintype.card S)).le
  rw [← sylvester X Y hr.ne']
  exact mul_pos hmin (pow_pos hr 2)

/-- Coordinates diagonalizing the real two-by-two determinant form. -/
private def left (M : Two) : ℂ := ⟨(M 0 0 + M 1 1) / 2, (M 1 0 - M 0 1) / 2⟩
private def right (M : Two) : ℂ := ⟨(M 0 0 - M 1 1) / 2, (M 1 0 + M 0 1) / 2⟩

private def bil (M N : Two) : ℝ :=
  (M 0 0 * N 1 1 + M 1 1 * N 0 0 - M 0 1 * N 1 0 - M 1 0 * N 0 1) / 2

private theorem encoding {ι : Type} (M : ι → Two) (i j : ι) :
    gram (left ∘ M) (right ∘ M) i j = bil (M i) (M j) := by
  simp only [gram, Arc.dot, Function.comp_apply, left, right, bil]
  ring

private theorem bil_self (M : Two) : bil M M = M.det := by
  unfold bil
  rw [det_fin_two]
  ring

private theorem det_gram {ι : Type} (M : ι → Two) (S : Finset ι) :
    (∑ i ∈ S, M i).det = ∑ i ∈ S, ∑ j ∈ S, gram (left ∘ M) (right ∘ M) i j := by
  rw [← bil_self]
  have h₁ (N : Two) : bil (∑ i ∈ S, M i) N = ∑ i ∈ S, bil (M i) N := by
    simp only [bil, Matrix.sum_apply, div_eq_mul_inv, Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, add_mul, sub_mul]
  have h₂ (N : Two) : bil N (∑ i ∈ S, M i) = ∑ i ∈ S, bil N (M i) := by
    simp only [bil, Matrix.sum_apply, div_eq_mul_inv, Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.mul_sum, add_mul, sub_mul]
  rw [h₁]
  simp only [h₂, encoding]

private theorem gram_false (bound : CutBound) (M : Fin n → Two)
    (hM : ∑ i, M i = 1) (hzero : ∀ i, (M i).det = 0)
    (l : Fin n → ℝ) (a D : ℝ) (ha : 0 < a) (ha' : a ≤ 1/2)
    (hd : a^2 ≤ D) (he : 3*(a-D)^2 ≥ D-a^2) (hl : D ≤ a)
    (hs : ∑ i, l i = 2*a)
    (hf : ∀ S : Finset (Fin n), 0 < D - (∑ i ∈ S, l i) + (∑ i ∈ S, M i).det) :
    False := by
  apply bound (left ∘ M) (right ∘ M) l a D ha ha' hd he hl _ _ hs
  · intro S
    rw [← det_gram]
    exact hf S
  · intro i
    rw [encoding, bil_self, hzero]
  · rw [← det_gram, hM, det_one]

/-- Taking complements implements the reciprocal-eigenvalue symmetry
without inverting the original matrix. -/
private theorem full_range (bound : CutBound) (M : Fin n → Two)
    (hM : ∑ i, M i = 1) (hzero : ∀ i, (M i).det = 0)
    (l : Fin n → ℝ) (a D : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hd : a^2 ≤ D) (he : 3*(a-D)^2 ≥ D-a^2) (hl : D ≤ a)
    (hs : ∑ i, l i = 2*a)
    (hf : ∀ S : Finset (Fin n), 0 < D - (∑ i ∈ S, l i) + (∑ i ∈ S, M i).det) :
    False := by
  rcases le_total a (1/2) with h | h
  · exact gram_false bound M hM hzero l a D ha h hd he hl hs hf
  let l' := fun i => (M i).trace - l i
  refine gram_false bound M hM hzero l' (1-a) (D+1-2*a)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_
  · simp only [l', Finset.sum_sub_distrib, ← Matrix.trace_sum, hM, hs, Matrix.trace_one,
      Fintype.card_fin]
    push_cast
    ring
  · intro S
    have hcompl : ∑ i ∈ Sᶜ, M i = 1 - ∑ i ∈ S, M i := by
      rw [eq_sub_iff_add_eq, Finset.sum_compl_add_sum, hM]
    have hlcompl : ∑ i ∈ Sᶜ, l i = 2*a - ∑ i ∈ S, l i := by
      rw [eq_sub_iff_add_eq, Finset.sum_compl_add_sum, hs]
    have hdet (N : Two) : (1 - N).det = 1 - N.trace + N.det := by
      simp [Matrix.det_fin_two, Matrix.trace_fin_two]
      ring
    have hpos := hf Sᶜ
    rw [hlcompl, hcompl, hdet] at hpos
    simp only [l', Finset.sum_sub_distrib, ← Matrix.trace_sum]
    linarith only [hpos]

private theorem normalize (bound : CutBound) (W : Fin n → Two)
    (hzero : ∀ i, (W i).det = 0) {r x y : ℝ} (hr : 0 < r) (hx : x ≤ 0) (hy : y ≠ 0)
    (hbad : y^2 ≤ 3*x^2)
    (ht : (∑ i, W i).trace = 2 * (x - r)) (hd : (∑ i, W i).det = (r - x)^2 + y^2)
    (hf : ∀ S : Finset (Fin n), 0 < r^2 + r * (∑ i ∈ S, W i).trace + (∑ i ∈ S, W i).det) :
    False := by
  let C := ∑ i, W i
  let d := C.det
  have hden : d = (r - x)^2 + y^2 := hd
  have hxy := sq_pos_of_ne_zero hy
  have hdpos : 0 < d := by rw [hden]; positivity
  have hu : IsUnit C.det := isUnit_iff_ne_zero.mpr hdpos.ne'
  let M := fun i => C⁻¹ * W i
  let l := fun i => -(r * (W i).trace) / d
  have hsum : ∑ i, M i = 1 := by
    simp only [M, ← Matrix.mul_sum]
    exact Matrix.nonsing_inv_mul C hu
  have hdet : ∀ i, (M i).det = 0 := by
    intro i
    rw [show M i = C⁻¹ * W i from rfl, det_mul, hzero, mul_zero]
  have htrace (S : Finset (Fin n)) : ∑ i ∈ S, l i = -(r * (∑ i ∈ S, W i).trace) / d := by
    simp only [l, div_eq_mul_inv, Matrix.trace_sum, Finset.mul_sum, neg_mul, Finset.sum_mul,
      Finset.sum_neg_distrib]
  have hrx := sub_pos.mpr (show x < r from lt_of_le_of_lt hx hr)
  refine full_range bound M hsum hdet l (r*(r-x)/d) (r^2/d)
    (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [div_lt_one hdpos, hden]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hr.le hx, sq_nonneg x]
  · field_simp
    nlinarith [hden]
  · field_simp
    nlinarith [hden, hbad]
  · exact div_le_div_of_nonneg_right (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hr.le hx])
      hdpos.le
  · rw [htrace, ht]
    ring
  intro S
  have hprod : d * (∑ i ∈ S, M i).det = (∑ i ∈ S, W i).det := by
    change C.det * _ = _
    rw [← det_mul]
    simp only [M, ← Matrix.mul_sum]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv C hu, Matrix.one_mul]
  rw [htrace]
  apply pos_of_mul_pos_right _ hdpos.le
  rw [mul_add, hprod, mul_sub, mul_div_cancel₀ _ hdpos.ne', mul_div_cancel₀ _ hdpos.ne',
    sub_neg_eq_add]
  exact hf S

private theorem square_rank (A : MatN) (r : ℝ) :
    (A * A - r ^ 2 • 1).rank ≤ (A - r • 1).rank := by
  have he : A * A - r ^ 2 • 1 = (A - r • 1) * (A + r • 1) := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      ← sq r, add_comm (r • A), add_sub_add_right_eq_sub]
  rw [he]
  exact rank_mul_le_left _ _

private theorem square_mem (A : MatN) (z : ℂ)
    (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) :
    z^2 ∈ spectrum ℂ ((A * A).map (algebraMap ℝ ℂ)) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, eval_charpoly,
    scalar_apply, ← smul_one_eq_diagonal, Matrix.map_mul]
  let B := A.map (algebraMap ℝ ℂ)
  have hm : (z ^ 2 • 1 - B * B) = (z • 1 - B) * (z • 1 + B) := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, ← sq z,
      add_comm (z • B), add_sub_add_right_eq_sub]
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, eval_charpoly,
    scalar_apply, ← smul_one_eq_diagonal] at hz
  rw [hm, Matrix.det_mul, hz, zero_mul]

end RankTwo
open RankTwo

/-- The strict sector of half-angle 2π/3 for P-matrices differing from a
scalar matrix by a map of rank at most two, in Cartesian coordinates. -/
theorem sector_rank_two {n : ℕ} (bound : CutBound)
    (A : Matrix (Fin n) (Fin n) ℝ) (h : IsP A) (r : ℝ) (hr : (A - r • 1).rank ≤ 2)
    (z : ℂ) (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) (hx : z.re ≤ 0) :
    3 * z.re ^ 2 < z.im ^ 2 := by
  by_contra! hbad
  have hy := nonreal h hz hx
  obtain ⟨t, ht, U, V, hf⟩ := positive_factor h hr
  obtain ⟨htr, hdet⟩ := compressed hz hy hf
  apply normalize bound (block U V) (block_det U V) ht hx hy hbad
  · rwa [block_sum]
  · rwa [block_sum]
  · exact block_pos h ht hf

/-- Squaring sharpens the sector to half-angle π/3 for the two-power class. -/
theorem sector_rank_two_sq {n : ℕ} (bound : CutBound)
    (A : Matrix (Fin n) (Fin n) ℝ) (h : IsP2 A) (r : ℝ) (hr : (A - r • 1).rank ≤ 2)
    (z : ℂ) (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) :
    0 < z.re ∧ z.im ^ 2 < 3 * z.re ^ 2 := by
  have hy : z.im ^ 2 < 3 * z.re ^ 2 := by
    by_contra! hbad
    have hx : (z ^ 2).re ≤ 0 := by
      rw [sq, Complex.mul_re]
      nlinarith [sq_nonneg z.re]
    have h₂ := sector_rank_two bound (A * A) h.2 (r^2) ((square_rank A r).trans hr)
      (z ^ 2) (square_mem A z hz) hx
    simp only [sq, Complex.mul_re, Complex.mul_im] at h₂
    nlinarith only [h₂, mul_nonneg (sub_nonneg.mpr hbad)
      (show 0 ≤ 3 * z.im ^ 2 - z.re ^ 2 by nlinarith [sq_nonneg z.re])]
  refine ⟨?_, hy⟩
  by_contra! hx
  exact hy.not_ge (sector_rank_two bound A h.1 r hr z hz hx).le

/-- Positive stability for real scalar-plus-rank-two P²-matrices. -/
theorem stable_rank_two {n : ℕ} (bound : CutBound)
    (A : Matrix (Fin n) (Fin n) ℝ) (h : IsP2 A) (r : ℝ) (hr : (A - r • 1).rank ≤ 2) :
    Stable A := fun z hz => (sector_rank_two_sq bound A h r hr z hz).1

end
end MF31
