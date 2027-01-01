module
public import MF31.Row
public import MF31.OddCoeff
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Reverse
import all MF31.Deletion
import all MF31.Row

/-!
# Conditional inequalities for odd orders

Replace the coefficients at odd distances from the leading term by their
contributions from the principal sets containing one specified coordinate.
The new polynomial has the same Hurwitz status. When it is Hurwitz, a
real factorization into linear and quadratic factors gives strict
coefficient inequalities at every odd distance at least three.
-/

@[expose] public section
namespace MF31.Conditional
open Matrix Polynomial ComplexConjugate FOWTCert Deletion Spectral
noncomputable section
variable {n : ℕ}

/-- Subtract from `p` the terms of `r` with parity opposite to `n`. -/
def splice (n : ℕ) (p r : ℝ[X]) : ℝ[X] :=
  p - C (1/2) * (r - C ((-1 : ℝ)^n) * r.comp (C (-1) * X))

private theorem raw (p r : ℝ[X]) (n j : ℕ) :
    (splice n p r).coeff j =
      p.coeff j - (1/2)*(r.coeff j - r.coeff j * (-1 : ℝ)^(n+j)) := by
  simp only [splice, coeff_sub, coeff_C_mul, comp_C_mul_X_coeff, pow_add]
  ring

theorem splice_even (p r : ℝ[X]) (n j : ℕ) (h : Even (n+j)) :
    (splice n p r).coeff j = p.coeff j := by
  rw [raw,h.neg_one_pow];ring

theorem splice_odd (p r : ℝ[X]) (n j : ℕ) (h : Odd (n+j)) :
    (splice n p r).coeff j = p.coeff j - r.coeff j := by
  rw [raw,h.neg_one_pow];ring

private theorem axis {u v : ℂ} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : 0 < ((u-v)*conj u).re) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    ((1:ℂ) - t) * u + t * (u - (1/2)*(v - s * conj v)) ≠ 0 := by
  intro he
  have e : u = t * ((1/2)*(v - s * conj v)) := by linear_combination he
  have h' : 0 < u.re^2 + u.im^2 - v.re*u.re - v.im*u.im := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im] at h
    linarith
  rcases hs with rfl|rfl
  · have a : u.re = 0 := by simpa using congrArg Complex.re e
    have b : u.im = t * v.im := by
      have he := congrArg Complex.im e
      simp [Complex.mul_im,Complex.mul_re] at he
      rw [he];ring
    rw [a,b] at h'
    nlinarith only [h',mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg v.im)]
  · have a : u.im = 0 := by simpa using congrArg Complex.im e
    have b : u.re = t * v.re := by
      have he := congrArg Complex.re e
      simp [Complex.mul_im,Complex.mul_re] at he
      rw [he];ring
    rw [a,b] at h'
    nlinarith only [h',mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg v.re)]

theorem splice_monic {p r : ℝ[X]} (hp : p.Monic) (dp : p.natDegree = n)
    (dr : r.natDegree ≤ n) : (splice n p r).Monic ∧ (splice n p r).natDegree = n := by
  have hd : (splice n p r).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [raw, coeff_eq_zero_of_natDegree_lt (dp.le.trans_lt hj),
      coeff_eq_zero_of_natDegree_lt (dr.trans_lt hj)]
    ring
  have hc : (splice n p r).coeff n = 1 := by
    rw [splice_even _ _ _ _ (Even.add_self n),← dp]
    simpa only [dp] using hp.coeff_natDegree
  have hm := monic_of_natDegree_le_of_coeff_eq_one n hd hc
  have he := natDegree_eq_of_le_of_coeff_ne_zero hd (by rw [hc];exact one_ne_zero)
  exact ⟨hm,he⟩

/-- A homotopy test that only needs a strict real inner product on the axis. -/
theorem hurwitz_splice_iff {p r : ℝ[X]} (hp : p.Monic) (dp : p.natDegree = n)
    (dr : r.natDegree ≤ n)
    (h : ∀ y : ℝ, let z := Complex.I * y
                  0 < ((aeval z p - aeval z r) * conj (aeval z p)).re) :
    IsHurwitz p ↔ IsHurwitz (splice n p r) := by
  obtain ⟨hm,he⟩ := splice_monic hp dp dr
  apply segment hp hm dp he
  intro t ht y
  have hs : (↑((-1 : ℝ)^n) : ℂ) = 1 ∨ (↑((-1 : ℝ)^n) : ℂ) = -1 := by
    rcases Nat.even_or_odd n with hn|hn <;> simp [hn.neg_one_pow]
  have hr : aeval (Complex.I * y) (r.comp (C (-1) * X)) =
      conj (aeval (Complex.I * y) r) := by
    rw [aeval_comp,← aeval_conj]
    simp
  simp only [splice,map_sub,map_mul,aeval_C,hr,Complex.coe_algebraMap]
  push_cast at hs ⊢
  exact axis ht (h y) _ hs

/-- The terms in `r` correspond to principal sets avoiding `i`. -/
def skipped (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i : Fin (n+1)) : ℝ[X] :=
  X * (-(A.submatrix i.succAbove i.succAbove)).charpoly

def rowPoly (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i : Fin (n+1)) : ℝ[X] :=
  splice (n+1) (-A).charpoly (skipped A i)

theorem stable_iff_rowPoly (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (h : IsP2 A) (i : Fin (n+1)) :
    Stable A ↔ IsHurwitz (rowPoly A i) := by
  rw [stable_iff]
  apply hurwitz_splice_iff (-A).charpoly_monic (by simp)
  · unfold skipped
    exact (natDegree_mul_le).trans (by simp [Nat.add_comm])
  intro y
  simpa only [skipped,map_mul,aeval_X,eval_shift] using Row.inner h i y

theorem rowPoly_monic (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i : Fin (n+1)) :
    (rowPoly A i).Monic ∧ (rowPoly A i).natDegree = n+1 := by
  apply splice_monic (-A).charpoly_monic (by simp)
  unfold skipped
  exact natDegree_mul_le.trans (by simp [Nat.add_comm])

/-- Sum of the principal minors of order `k`. -/
def minors (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.powersetCard k, A.principalMinor s

/-- Part of that sum on principal sets containing `i`. -/
def through (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (k : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.powersetCard k, if i ∈ s then A.principalMinor s else 0

theorem minors_eq (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n) :
    minors A k = (-A).charpoly.coeff (n-k) := by
  have h := charpoly_coeff_eq_sum_minors (-A) k (by simpa using hk)
  rw [Fintype.card_fin,Finset.mul_sum] at h
  rw [h,minors]
  apply Finset.sum_congr rfl
  intro s hs
  have he := (Finset.mem_powersetCard.mp hs).2
  simp only [principalMinor_def, Matrix.submatrix_neg, Pi.neg_apply, det_neg,
    Fintype.card_coe,he,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow]

theorem skipped_eq (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i : Fin (n+1)) :
    skipped A i = (-(A.updateRow i 0)).charpoly := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  apply Polynomial.funext
  intro z
  rw [eval_map_algebraMap,eval_map_algebraMap,skipped,map_mul,aeval_X,
    eval_shift,eval_shift]
  simpa using (Row.evaluation A i 0 0 z).symm

theorem through_eq (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (i : Fin (n+1)) (k : ℕ) (hk : k ≤ n+1) :
    through A i k = ((-A).charpoly - skipped A i).coeff (n+1-k) := by
  rw [coeff_sub,skipped_eq,← minors_eq _ k hk,← minors_eq _ k hk,
    minors,minors,← Finset.sum_sub_distrib,through]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs with hi
  · have hz : (A.updateRow i 0).principalMinor s = 0 := by
      rw [principalMinor_def]
      apply det_eq_zero_of_row_eq_zero (⟨i,hi⟩ : s)
      intro j
      simp
    rw [hz,sub_zero]
  have he : (A.updateRow i 0).principalMinor s = A.principalMinor s := by
    rw [principalMinor_def,principalMinor_def]
    congr 1
    ext j k
    have hn : j.val ≠ i := fun h => hi (h ▸ j.property)
    rw [submatrix_apply,submatrix_apply,updateRow_ne hn]
  rw [he,sub_self]

theorem through_one (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    through A i 1 = A i i := by
  rw [through,Finset.sum_eq_single {i}]
  · simp only [Finset.mem_singleton,ite_true,principalMinor_def,det_unique,
      submatrix_apply]
    simp
  · intro s hs hne
    rw [ite_eq_right]
    obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs).2
    simpa [eq_comm] using hne
  · simp [Finset.mem_powersetCard]

theorem through_sum (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ∑ i, through A i k = k * minors A k := by
  unfold through minors
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.sum_ite_mem _ _ (fun _ => A.principalMinor s), Finset.univ_inter,
    Finset.sum_const, (Finset.mem_powersetCard.mp hs).2,nsmul_eq_mul]

theorem through_odd (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (i : Fin (n+1)) (k : ℕ) (hk : k ≤ n+1) (ho : Odd k) :
    through A i k = (rowPoly A i).coeff (n+1-k) := by
  have h : Odd (n+1+(n+1-k)) := by
    rw [Nat.odd_iff] at ho ⊢
    omega
  rw [through_eq _ _ k hk,coeff_sub,rowPoly,splice_odd _ _ _ _ h]

theorem through_lt {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hp : IsP2 A)
    (hs : Stable A) (i : Fin m) (j : ℕ) (he : Even j) (hj : 0 < j) (hl : j+1 ≤ m) :
    through A i (j+1) < A i i * minors A j := by
  cases m with
  | zero => omega
  | succ n =>
    obtain ⟨hm,hd⟩ := rowPoly_monic A i
    have h := odd_coeff_bound _ hm ((stable_iff_rowPoly A hp i).mp hs) j he hj (by omega)
    have hj' : Even (n+1+(n+1-j)) := by rw [Nat.even_iff] at he ⊢;omega
    have ho : Odd (j+1) := by rw [Nat.even_iff] at he;rw [Nat.odd_iff];omega
    rw [hd,← through_odd _ _ _ hl ho,← through_odd _ _ 1 (by omega) (by decide),
      through_one] at h
    rw [minors_eq _ _ (by omega)]
    unfold rowPoly at h
    rwa [splice_even _ _ _ _ hj'] at h

theorem odd_sum_lt (A : Matrix (Fin n) (Fin n) ℝ) (hp : IsP2 A)
    (hs : Stable A) (j : ℕ) (he : Even j) (hj : 0 < j) (hl : j+1 ≤ n) :
    (↑(j+1 : ℕ) : ℝ) * minors A (j+1) < A.trace * minors A j := by
  have : NeZero n := ⟨by omega⟩
  rw [← through_sum, Matrix.trace, Finset.sum_mul]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
    through_lt A hp hs i j he hj hl

end
end MF31.Conditional

#print axioms MF31.Conditional.stable_iff_rowPoly
#print axioms MF31.Conditional.through_lt
#print axioms MF31.Conditional.odd_sum_lt
