module

public import MF31.Conditional
public import MF31.CountPath
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import all MF31.Spectral
import all MF31.Deletion
import all MF31.Conditional
import all MF31.OddCoeff

/-!
# A pair of matrices differing by a rank-one matrix

The determinant of a rank-one purely imaginary perturbation of a real
invertible matrix has unchanged real part. For the product of opposite
shifts of two such matrices, this yields a strict inner product test.
-/
@[expose] public section
namespace MF31.Conditional
open Matrix Polynomial ComplexConjugate FOWTCert Deletion Spectral
noncomputable section
variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℝ

private theorem det_real (D : M) (hd : 0 < D.det) (u v : Fin n → ℝ) (y : ℝ) :
    ((Complex.ofRealHom.mapMatrix D +
      (Complex.I*y) • Complex.ofRealHom.mapMatrix (vecMulVec u v)).det).re = D.det := by
  let U := fun i => Complex.I*y*(u i : ℂ)
  let V := fun i => (v i : ℂ)
  have eq : (Complex.I*y) • Complex.ofRealHom.mapMatrix (vecMulVec u v) =
      replicateCol Unit U * replicateRow Unit V := by
    ext i j
    simp [Matrix.mul_apply,vecMulVec_apply, U,V,RingHom.mapMatrix_apply,mul_assoc]
  have hi : IsUnit (Complex.ofRealHom.mapMatrix D).det := by
    rw [← RingHom.map_det]
    exact (isUnit_iff_ne_zero.mpr hd.ne').map Complex.ofRealHom
  have hinv : (Complex.ofRealHom.mapMatrix D)⁻¹ = Complex.ofRealHom.mapMatrix D⁻¹ := by
    apply inv_eq_right_inv
    rw [← map_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd.ne'), map_one]
  rw [eq,det_add_replicateCol_mul_replicateRow hi,det_unique (n:=Unit),hinv,
    Matrix.add_apply,Matrix.one_apply_eq, ← RingHom.map_det]
  simp [Matrix.mul_apply,U,V,RingHom.mapMatrix_apply,Complex.re_sum,Complex.im_sum,
    Complex.mul_re,Complex.mul_im]

private theorem prod_shift (A B : M) (y : ℝ) :
    shift A (Complex.I*y) * shift B (-(Complex.I*y)) =
      Complex.ofRealHom.mapMatrix (y^2 • 1 + A*B) +
      (Complex.I*y) • Complex.ofRealHom.mapMatrix (B-A) := by
  have hm : Complex.ofRealHom.mapMatrix (y^2 • (1:M)) =
      (y:ℂ)^2 • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [h,RingHom.mapMatrix_apply]
  have hI : (Complex.I*y) * (-(Complex.I*y)) = (y:ℂ)^2 := by
    rw [mul_neg,← sq,mul_pow,Complex.I_sq]
    ring
  unfold shift
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    hI, neg_smul, map_add, map_mul, map_sub, hm, smul_sub]
  abel

/-- No hypothesis on the individual principal minors of either factor. -/
theorem rank_one_axis (A B : M) (u v : Fin n → ℝ) (he : B-A = vecMulVec u v)
    (hp : ∀ r : ℝ, 0 ≤ r → 0 < (r • 1 + A*B).det) (y : ℝ) :
    0 < (aeval (Complex.I*y) (-A).charpoly *
      conj (aeval (Complex.I*y) (-B).charpoly)).re := by
  have hd := hp (y^2) (sq_nonneg y)
  rw [eval_shift,eval_shift,conj_shift,← Matrix.det_mul,prod_shift,he,det_real _ hd]
  exact hd

private theorem avoid (A B : M) (u v : Fin n → ℝ) (he : B-A = vecMulVec u v)
    (hp : ∀ r : ℝ, 0 ≤ r → 0 < (r • 1 + A*B).det)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (y : ℝ) :
    ((1:ℂ) - t) * aeval (Complex.I*y) (-A).charpoly +
    t * aeval (Complex.I*y) (-B).charpoly ≠ 0 := by
  have h := rank_one_axis A B u v he hp y
  apply separate ht _ h
  have hx : aeval (Complex.I*y) (-A).charpoly ≠ 0 := by
    intro hx
    simp [hx] at h
  rw [Complex.mul_conj]
  exact Complex.normSq_pos.mpr hx

/-- The two factors have the same number of eigenvalues in the closed
left half-plane, counting multiplicities. -/
theorem rank_one_count (A B : M) (u v : Fin n → ℝ) (he : B-A = vecMulVec u v)
    (hp : ∀ r : ℝ, 0 ≤ r → 0 < (r • 1 + A*B).det) :
    Cube.badCount A = Cube.badCount B :=
  count_segment (n:=n) (-A).charpoly_monic (-B).charpoly_monic
    (by simp) (by simp) (avoid A B u v he hp)

theorem rank_one_stable (A B : M) (u v : Fin n → ℝ) (he : B-A = vecMulVec u v)
    (hp : ∀ r : ℝ, 0 ≤ r → 0 < (r • 1 + A*B).det) :
    Stable A ↔ Stable B := by
  rw [stable_iff,stable_iff]
  exact segment (n:=n) (-A).charpoly_monic (-B).charpoly_monic
    (by simp) (by simp) (avoid A B u v he hp)

theorem rank_one_trace (A B : M) (u v : Fin n → ℝ) (he : B-A = vecMulVec u v)
    (hp : ∀ r : ℝ, 0 ≤ r → 0 < (r • 1 + A*B).det)
    (hs : Stable A) (hn : 0 < n) : 0 < B.trace := by
  have hs' := (stable_iff B).mp ((rank_one_stable A B u v he hp).mp hs)
  have hd : (-B).charpoly.natDegree = n := by simp
  have h := (good_hurwitz _ (-B).charpoly_monic hs').pos 1 (by omega)
  rw [coeff_reverse,hd,revAt_le hn] at h
  have : NeZero n := ⟨by omega⟩
  have ht := Matrix.trace_eq_neg_charpoly_coeff (-B)
  rw [Fintype.card_fin,trace_neg,neg_inj] at ht
  rwa [ht]

/-- A version with an explicit rank-one correction to the square. -/
theorem corrected_trace (S : M) (u v : Fin n → ℝ)
    (hp : IsP (S*S + vecMulVec u v)) (hs : Stable S) (hn : 0 < n) :
    0 < (S⁻¹ * (S*S + vecMulVec u v)).trace := by
  have hi : IsUnit S.det := by
    rw [isUnit_iff_ne_zero]
    intro he
    have hz : aeval (0:ℂ) (-S).charpoly = 0 := by
      rw [eval_shift,shift,zero_smul,zero_add,← RingHom.map_det,he,map_zero]
    exact (lt_irrefl (0:ℝ)) (((stable_iff S).mp hs).2 _ hz)
  refine rank_one_trace S _ (S⁻¹ *ᵥ u) v ?_ ?_ hs hn
  · rw [Matrix.mul_add,← Matrix.mul_assoc,nonsing_inv_mul S hi,one_mul,mul_vecMulVec,
      add_sub_cancel_left]
  intro r hr
  rw [← Matrix.mul_assoc,mul_nonsing_inv S hi,one_mul]
  rcases hr.eq_or_lt with rfl|hr
  · rw [zero_smul,zero_add]
    have h := shift_zero hp
    rw [shift,zero_smul,zero_add,← RingHom.map_det] at h
    exact h
  exact shift_pos hp _ hr

/-- The odd-order estimate with odd and even minors from different matrices. -/
theorem mixed_odd (A B : M) (u v : Fin n → ℝ) (he : B-A = vecMulVec u v)
    (hp : ∀ r : ℝ, 0 ≤ r → 0 < (r • 1 + A*B).det)
    (hs : Stable A) (j : ℕ) (hj : 0 < j) (hev : Even j) (hl : j+1 ≤ n) :
    minors B (j+1) < B.trace * minors A j := by
  let p := (-A).charpoly
  let q := (-B).charpoly
  have hm : p.Monic := (-A).charpoly_monic
  have hd : p.natDegree = n := by simp [p]
  have hd' : (p-q).natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (by simp [p,q])
  obtain ⟨hm',he'⟩ := splice_monic hm hd hd'
  have h : IsHurwitz (splice n p (p-q)) := by
    refine (hurwitz_splice_iff hm hd hd' ?_).mp ((stable_iff A).mp hs)
    intro y
    dsimp only
    rw [map_sub,sub_sub_cancel]
    have k := rank_one_axis A B u v he hp y
    unfold p q
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im] at k ⊢
    linarith
  have h' := odd_coeff_bound _ hm' h j hev hj (by omega)
  have ho : Odd (n+(n-(j+1))) := by rw [Nat.even_iff] at hev;rw [Nat.odd_iff];omega
  have ho' : Odd (n+(n-1)) := by rw [Nat.odd_iff];omega
  have he'' : Even (n+(n-j)) := by rw [Nat.even_iff] at hev ⊢;omega
  rw [he',splice_odd _ _ _ _ ho,splice_odd _ _ _ _ ho',splice_even _ _ _ _ he'',
    coeff_sub,coeff_sub,sub_sub_cancel,sub_sub_cancel] at h'
  have : NeZero n := ⟨by omega⟩
  have ht := Matrix.trace_eq_neg_charpoly_coeff (-B)
  rw [Fintype.card_fin,trace_neg,neg_inj] at ht
  rwa [ht,minors_eq _ _ hl,minors_eq _ _ (by omega)]

end
end MF31.Conditional

#print axioms MF31.Conditional.rank_one_count
#print axioms MF31.Conditional.rank_one_stable
#print axioms MF31.Conditional.rank_one_trace

#print axioms MF31.Conditional.mixed_odd
#print axioms MF31.Conditional.corrected_trace
