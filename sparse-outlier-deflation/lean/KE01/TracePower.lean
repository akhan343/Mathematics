import KE01.StackLeverage
import KE01.Spectrum

/-! # Rank-one differences of odd powers of symmetric matrices

Finite-dimensional trace moments for ridge sampling. No exponential
matrix inequality or complex random variables are used. -/
noncomputable section
open Matrix Finset
namespace KE01.TracePower
variable {n : ℕ} {A B : Mat n} {x : Vec n}

def q (A : Mat n) (j : ℕ) (x : Vec n) := x ⬝ᵥ ((A ^ j) *ᵥ x)

def coord (hA : A.IsHermitian) (x : Vec n) : Vec n :=
  star hA.eigenvectorUnitary *ᵥ x

theorem power_diag (hA : A.IsHermitian) (j : ℕ) :
    A ^ j = (hA.eigenvectorUnitary : Mat n) *
              diagonal (fun i => hA.eigenvalues i ^ j) *
              star (hA.eigenvectorUnitary : Mat n) := by
  have h : (A ^ j) = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (diagonal (fun i => hA.eigenvalues i ^ j)) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_pow, diagonal_pow]
    simp [Pi.pow_def]
  simpa [Unitary.conjStarAlgAut_apply] using h

theorem q_spectral (hA : A.IsHermitian) (j : ℕ) (x : Vec n) :
    q A j x = ∑ i, hA.eigenvalues i ^ j * (coord hA x i)^2 := by
  unfold q
  rw [power_diag hA]
  simp only [← mulVec_mulVec]
  rw [← dotProduct_transpose_mulVec]
  simp only [coord, star, Matrix.conjTranspose_eq_transpose_of_trivial,
    dotProduct, mulVec_diagonal]
  exact sum_congr rfl fun _ _ => by ring

theorem tr_spectral (hA : A.IsHermitian) (j : ℕ) :
    (A^j).trace = ∑ i, hA.eigenvalues i ^ j := by
  rw [power_diag hA, trace_mul_cycle]
  simp [star, Matrix.conjTranspose_eq_transpose_of_trivial, ortho_t, trace_diagonal]

theorem coord_len (hA : A.IsHermitian) (x : Vec n) :
    ∑ i, (coord hA x i)^2 = len2 x := by
  simpa [q, len2] using (q_spectral hA 0 x).symm

theorem q_nonneg (hA : A.IsHermitian) (j : ℕ) (x : Vec n) : 0 ≤ q A (2*j) x := by
  rw [q_spectral hA]
  apply sum_nonneg
  intro i _
  rw [pow_mul]
  positivity

theorem tr_nonneg (hA : A.IsHermitian) (j : ℕ) : 0 ≤ (A^(2*j)).trace := by
  rw [tr_spectral hA]
  exact sum_nonneg fun _ _ => by rw [pow_mul]; positivity

theorem tr_odd (hA : A.IsHermitian) (j : ℕ) :
    2 * (A^(2*j+1)).trace ≤ (A^(2*(j+1))).trace + (A^(2*j)).trace := by
  rw [tr_spectral hA, tr_spectral hA, tr_spectral hA, Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [pow_succ, Nat.mul_add, Nat.mul_one, pow_add]
  have hp : 0 ≤ hA.eigenvalues i ^ (2*j) := by rw [pow_mul]; positivity
  linarith [mul_nonneg hp (sq_nonneg (hA.eigenvalues i - 1))]

private theorem scalars {a b : ℝ} {r s t : ℕ} (h : r + s = 2*t) :
    a^r * b^s ≤ a^(2*t) + b^(2*t) := by
  have he (x : ℝ) : x^(2*t) = |x|^(2*t) := by rw [pow_mul, pow_mul, sq_abs]
  rw [he a, he b]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_pow, abs_pow]
  rcases le_total |a| |b| with h'|h'
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← h, pow_add]
    gcongr
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← h, pow_add]
    gcongr

theorem mixed (hA : A.IsHermitian) (hB : B.IsHermitian) (x : Vec n)
    {r s t : ℕ} (h : r+s = 2*t) :
    q A r x * q B s x ≤ len2 x * (q A (2*t) x + q B (2*t) x) := by
  have bound := sum_le_sum (s := univ) fun i (_ : i ∈ (univ : Finset (Fin n))) =>
    sum_le_sum (s := univ) fun j (_ : j ∈ (univ : Finset (Fin n))) =>
      mul_le_mul_of_nonneg_right
       (scalars (a := hA.eigenvalues i) (b := hB.eigenvalues j) h)
       (show 0 ≤ (coord hA x i)^2 * (coord hB x j)^2 by positivity)
  simp only [q_spectral hA, q_spectral hB]
  refine le_trans (le_of_eq ?_) (bound.trans (le_of_eq ?_))
  · simp only [Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · rw [mul_add, mul_comm (len2 x), ← coord_len hA x]
    nth_rw 1 [coord_len hA x]
    rw [← coord_len hB x]
    simp only [Finset.sum_mul, Finset.mul_sum, ← sum_add_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private theorem difference (A B : Mat n) (j : ℕ) :
    A^j - B^j = ∑ i ∈ range j, B^(j-1-i) * (A-B) * A^i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step : A^(j+1) - B^(j+1) = B * (A^j - B^j) + (A-B)*A^j := by
      rw [pow_succ', pow_succ']
      noncomm_ring
    rw [step, ih, sum_range_succ, Finset.mul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [show j-i = j-1-i+1 by omega, pow_succ']
    simp only [Matrix.mul_assoc]

theorem rank_one_trace (A : Mat n) (x : Vec n) :
    (vecMulVec x x * A).trace = x ⬝ᵥ (A *ᵥ x) := by
  rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

private theorem rank_one_quad (A B : Mat n) (x : Vec n) (a : ℝ) :
    x ⬝ᵥ ((B * (a • vecMulVec x x) * A) *ᵥ x) =
    a * ((x ⬝ᵥ (B *ᵥ x)) * (x ⬝ᵥ (A *ᵥ x))) := by
  have he (y : Vec n) : vecMulVec x x *ᵥ y = (x ⬝ᵥ y) • x := by
    rw [vecMulVec_mulVec]
    ext i
    exact mul_comm _ _
  rw [← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec, he, mulVec_smul, mulVec_smul,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem q_increment (hA : A.IsHermitian) (hB : B.IsHermitian)
    {a : ℝ} (ha : 0 ≤ a) (h : A-B = a • vecMulVec x x) (t : ℕ) :
    q A (2*t+1) x - q B (2*t+1) x ≤
      (2*t+1:ℕ) * (a * len2 x) * (q A (2*t) x + q B (2*t) x) := by
  unfold q
  rw [← dotProduct_sub, ← sub_mulVec, difference, h, sum_mulVec, dotProduct_sum]
  rw [mul_assoc]
  have he := sum_le_sum (s := range (2*t+1)) fun i hi =>
      mul_le_mul_of_nonneg_left (mixed hB hA x
        (show (2*t+1-1-i)+i = 2*t by have := mem_range.mp hi; omega)) ha
  simp only [sum_const, card_range, nsmul_eq_mul, q] at he
  simp only [rank_one_quad]
  refine he.trans ?_
  exact le_of_eq (by ring)

theorem control (hA : A.IsHermitian) {t : ℕ} (ht : 0 < t)
    (h : (A^(2*t)).trace ≤ (1/2:ℝ)^(2*t)) (x : Vec n) :
    |x ⬝ᵥ (A *ᵥ x)| ≤ len2 x / 2 := by
  rw [tr_spectral hA] at h
  have he (i : Fin n) : |hA.eigenvalues i| ≤ 1/2 := by
    apply le_of_pow_le_pow_left₀ (by omega : 2*t ≠ 0) (by norm_num)
    rw [pow_mul, sq_abs, ← pow_mul]
    exact (single_le_sum (f := fun i => hA.eigenvalues i^(2*t))
      (fun j _ => by rw [pow_mul]; positivity) (mem_univ i)).trans h
  have hq := q_spectral hA 1 x
  simp only [q, pow_one] at hq
  rw [hq, ← coord_len hA x, Finset.sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [abs_mul, abs_of_nonneg (sq_nonneg (coord hA x i))]
  linarith [mul_le_mul_of_nonneg_right (he i) (sq_nonneg (coord hA x i))]


/-- The whitened rows form a contraction. -/
def Contract {m : ℕ} (w : Fin m → Vec n) :=
  ∀ x : Vec n, ∑ i, (w i ⬝ᵥ x)^2 ≤ len2 x

theorem frame {m : ℕ} {w : Fin m → Vec n} (hw : Contract w)
    (hA : A.IsHermitian) (t : ℕ) :
    (∑ i, q A (2*t) (w i)) ≤ (A^(2*t)).trace := by
  have ha : (A^t)ᵀ = A^t := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (hA.pow t).eq
  have hq (x : Vec n) : q A (2*t) x = ∑ j, (x ⬝ᵥ (A^t) j)^2 := by
    unfold q
    rw [two_mul, pow_add, ← mulVec_mulVec]
    nth_rw 1 [← ha]
    rw [dotProduct_transpose_mulVec]
    change len2 _ = _
    rw [len2_sum]
    exact sum_congr rfl fun j _ => by rw [dotProduct_comm x ((A^t) j)]; rfl
  simp only [hq]
  rw [sum_comm]
  refine (sum_le_sum (fun j _ => hw ((A^t) j))).trans_eq ?_
  rw [two_mul, pow_add]
  nth_rw 3 [← ha]
  rfl

end KE01.TracePower
