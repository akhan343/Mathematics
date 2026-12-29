import RA17.Words

/-!
# Degree and coefficient budgets for integer Collins projection

Budgets count signed variable words before cancellation. Splitting out one
variable never increases the word count of an individual coefficient. Every
principal subresultant coefficient is a determinant of order at most twice the
old degree. The estimates apply to every reductum, including the zero polynomial.
-/

namespace RA17

open MvPolynomial

namespace Budget

variable {ι : Type} {D E H K n : ℕ} {p q : MvPolynomial ι ℤ}

theorem null (D H : ℕ) : Budget D H (0 : MvPolynomial ι ℤ) :=
  Budget.zero.mono (Nat.zero_le D) (Nat.zero_le H)

theorem var (i : ι) : Budget 1 1 (X i) := by
  simpa using Budget.varMul i Budget.one

theorem mul (hp : Budget D H p) (hq : Budget E K q) :
    Budget (D + E) (H * K) (p * q) := by
  induction hp with
  | zero => simp only [zero_mul]; exact null _ _
  | one => simpa using hq
  | neg _ ih => rw [neg_mul]; exact ih.neg
  | add _ _ ih ih' => rw [add_mul, add_mul]; exact ih.add ih'
  | varMul i _ ih =>
    rw [mul_assoc, Nat.add_right_comm _ 1 E]
    exact Budget.varMul i ih
  | mono _ hd hh ih =>
    exact ih.mono (Nat.add_le_add_right hd _) (Nat.mul_le_mul_right _ hh)

theorem square (hp : Budget D H p) : Budget (D + D) (H * H) (p ^ 2) := by
  rw [sq]
  exact hp.mul hp

theorem sum {α : Type} (s : Finset α) (f : α → MvPolynomial ι ℤ)
    (hf : ∀ i, Budget D H (f i)) : Budget D (s.card * H) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact null _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm _ H]
    exact (hf i).add ih

theorem prod {α : Type} (s : Finset α) (f : α → MvPolynomial ι ℤ)
    (hf : ∀ i, Budget D H (f i)) : Budget (s.card * D) (H ^ s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.card_empty, zero_mul, pow_zero]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, pow_succ, mul_comm (f i)]
    exact ih.mul (hf i)

theorem det {k : ℕ} (M : Matrix (Fin k) (Fin k) (MvPolynomial ι ℤ))
    (h : ∀ i j, Budget D H (M i j)) : Budget (k * D) (k.factorial * H ^ k) M.det := by
  rw [Matrix.det_apply']
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin k))).card = k.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  apply Budget.sum
  intro σ
  have hprod := Budget.prod Finset.univ (fun i => M (σ i) i) (fun i => h (σ i) i)
  rw [Finset.card_univ, Fintype.card_fin] at hprod
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using hprod
  · simpa [hs] using hprod.neg

theorem mulNat (hp : Budget D H p) (t : ℕ) : Budget D (t * H) (p * (t : MvPolynomial ι ℤ)) := by
  induction t with
  | zero => rw [Nat.cast_zero, mul_zero]; exact null _ _
  | succ t ih => rw [Nat.succ_mul, Nat.cast_succ, mul_add, mul_one]; exact ih.add hp

/-- Split off coordinate zero. The same budget works for each coefficient separately. -/
theorem split {f : MvPolynomial (Fin (n + 1)) ℤ} (h : Budget D H f) :
    (finSuccEquiv ℤ n f).natDegree ≤ D ∧ ∀ i, Budget D H ((finSuccEquiv ℤ n f).coeff i) := by
  induction h with
  | zero =>
    rw [map_zero]
    exact ⟨by simp, fun i => by rw [Polynomial.coeff_zero]; exact zero⟩
  | one =>
    rw [map_one]
    refine ⟨by simp, fun i => ?_⟩
    rw [Polynomial.coeff_one]
    split
    · exact one
    · exact null _ _
  | neg _ ih =>
    rw [map_neg, Polynomial.natDegree_neg]
    exact ⟨ih.1, fun i => by rw [Polynomial.coeff_neg]; exact (ih.2 i).neg⟩
  | add _ _ ih ih' =>
    rw [map_add]
    refine ⟨Polynomial.natDegree_add_le_of_degree_le ih.1 ih'.1, fun i => ?_⟩
    rw [Polynomial.coeff_add]
    exact (ih.2 i).add (ih'.2 i)
  | @varMul D H p i _ ih =>
    rw [map_mul]
    cases i using Fin.cases with
    | zero =>
      rw [finSuccEquiv_X_zero]
      refine ⟨Polynomial.natDegree_mul_le.trans ?_, fun i => ?_⟩
      · rw [Polynomial.natDegree_X, add_comm]
        exact Nat.add_le_add_right ih.1 _
      · cases i with
        | zero => rw [Polynomial.coeff_X_mul_zero]; exact null _ _
        | succ i =>
          rw [Polynomial.coeff_X_mul]
          exact (ih.2 i).mono (Nat.le_succ D) le_rfl
    | succ j =>
      rw [finSuccEquiv_X_succ]
      refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans (ih.1.trans (Nat.le_succ D)), fun i => ?_⟩
      rw [Polynomial.coeff_C_mul]
      exact Budget.varMul j (ih.2 i)
  | mono _ hd hh ih => exact ⟨ih.1.trans hd, fun i => (ih.2 i).mono hd hh⟩

end Budget

namespace Projection

open Polynomial

variable {n D H : ℕ}

private def Fits (D H : ℕ) (p : Polynomial (MvPolynomial (Fin n) ℤ)) : Prop :=
  p.natDegree ≤ D ∧ ∀ i, Budget D H (p.coeff i)

variable {p q : Polynomial (MvPolynomial (Fin n) ℤ)}

private theorem Fits.reductum (hp : Fits D H p) (hq : q ∈ p.reducta) : Fits D H q := by
  obtain ⟨k, rfl⟩ := Polynomial.mem_reducta.mp hq
  constructor
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [Polynomial.coeff_reductum, Polynomial.coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt hi),
      ite_self]
  · intro i
    rw [Polynomial.coeff_reductum]
    split
    · exact hp.2 i
    · exact Budget.null _ _

private theorem Fits.relax (hp : Fits D H p) : Fits D ((D + 1) * H + 1) p :=
  ⟨hp.1, fun i => (hp.2 i).mono le_rfl (by rw [Nat.succ_mul]; omega)⟩

private theorem Fits.deriv (hp : Fits D H p) : Fits D ((D + 1) * H + 1) p.derivative := by
  refine ⟨(Polynomial.natDegree_derivative_le _).trans
    ((Nat.sub_le _ _).trans hp.1), fun i => ?_⟩
  rw [Polynomial.coeff_derivative, ← Nat.cast_succ]
  by_cases hi : i ≤ D
  · exact ((hp.2 (i + 1)).mulNat (i + 1)).mono le_rfl
      ((Nat.mul_le_mul_right H (Nat.succ_le_succ hi)).trans (Nat.le_succ _))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt (by omega)), zero_mul]
    exact Budget.null _ _

private theorem psc_budget (hp : Fits D ((D + 1) * H + 1) p)
    (hq : Fits D ((D + 1) * H + 1) q) (j : ℕ) :
    Budget (stepD D) (stepH D H) (psc p q p.natDegree q.natDegree j) := by
  rw [Polynomial.psc_def]
  let k := (p.natDegree - j) + (q.natDegree - j)
  have hk : k ≤ D + D := Nat.add_le_add ((Nat.sub_le _ _).trans hp.1)
    ((Nat.sub_le _ _).trans hq.1)
  have hm : ∀ i t, Budget D ((D + 1) * H + 1)
      (subresultantMatrix p q p.natDegree q.natDegree j i t) := by
    intro i t
    induction t using Fin.addCases with
    | left t =>
      rw [subresultantMatrix_castAdd]
      split
      · exact hq.2 _
      · exact Budget.null _ _
    | right t =>
      rw [subresultantMatrix_natAdd]
      split
      · exact hp.2 _
      · exact Budget.null _ _
  exact (Budget.det _ hm).mono
    ((Nat.mul_le_mul_right D hk).trans (Nat.le_add_left _ _))
    ((Nat.mul_le_mul (Nat.factorial_le hk) (Nat.pow_le_pow_right (Nat.succ_pos _) hk)).trans
      (Nat.le_add_left _ _))

/-- A uniform bound for one step of integer Collins projection, including
derivative pairs and pairs of two arbitrary reducta. -/
theorem project {P : Finset (MvPolynomial (Fin (n + 1)) ℤ)}
    (h : ∀ f ∈ P, Budget D H f) :
    ∀ f ∈ P.integerProjection, Budget (stepD D) (stepH D H) f := by
  rw [Finset.integerProjection_def]
  have fit : ∀ p ∈ P.image (finSuccEquiv ℤ n), ∀ r ∈ p.reducta, Fits D H r := by
    intro p hp r hr
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
    exact Fits.reductum (Budget.split (h f hf)) hr
  intro f hf
  rcases Finset.mem_collinsProjection.mp hf with
    ⟨p, hp, r, hr, i, _, rfl⟩ | ⟨p, hp, r, hr, j, _, rfl⟩ |
    ⟨p, hp, r, hr, q, hq, s, hs, j, _, rfl⟩
  · exact ((fit p hp r hr).2 i).mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · exact psc_budget (fit p hp r hr).relax (fit p hp r hr).deriv j
  · exact psc_budget (fit p hp r hr).relax (fit q hq s hs).relax j

end Projection

#print axioms Budget.mul
#print axioms Budget.square
#print axioms Budget.sum
#print axioms Budget.prod
#print axioms Budget.det
#print axioms Budget.split
#print axioms Projection.project

end RA17
