module

public import RA17.Bands.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Extreme occupied bands

Index the bands by the sum of the two zero-based matrix indices. The
highest occupied band gives a triangular minor. If there are at most two
nonzero entries on that band then two generic coefficient rows already
exclude it. A single generic coefficient row excludes singleton bands.
-/

@[expose] public section
noncomputable section

namespace RA17.Bands

open Matrix Finset
open scoped Classical

variable {d p : ℕ} {q : Slot d → ℂ} {A : CMat d}

private def active (A : CMat d) (z : ℕ) : Finset (Fin (d + 1)) :=
  univ.filter fun i => ∃ j, A i j ≠ 0 ∧ i.val + j.val = z

private theorem mem_active {i : Fin (d + 1)} {z : ℕ} :
    i ∈ active A z ↔ ∃ j, A i j ≠ 0 ∧ i.val + j.val = z := by
  simp [active]

/-- Each occupied position of the highest band contributes one pivot. -/
private theorem active_le_rank {z : ℕ} (hm : ∀ t ∈ supp A, t ≤ z) :
    (active A z).card ≤ A.rank := by
  have h (i : active A z) : ∃ j, A i.val j ≠ 0 ∧ i.val.val + j.val = z :=
    mem_active.mp i.property
  choose col hc hs using h
  let row : active A z → Fin (d + 1) := Subtype.val
  have ht : (A.submatrix row col).IsUpperTriangular := by
    intro i j hij
    change j.val.val < i.val.val at hij
    by_contra hn
    have hle : i.val.val + (col j).val ≤ z :=
      hm _ (mem_supp.mpr ⟨i.val, col j, hn, rfl⟩)
    have := hs j
    omega
  have hd : (A.submatrix row col).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular ht]
    exact prod_ne_zero_iff.mpr fun i _ => hc i
  have hle := Matrix.rank_submatrix_le A row col
  rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_coe] at hle
  exact hle

private def term (q : Slot d → ℂ) (A : CMat d) (z : Fin (2 * d + 1)) (l : Fin 3)
    (i : Fin (d + 1)) : ℂ :=
  ∑ j : Fin (d + 1), if i.val + j.val = z.val then q (z, l, i) * A i j else 0

private theorem term_at {i j : Fin (d + 1)} {z : Fin (2 * d + 1)} (l : Fin 3)
    (he : i.val + j.val = z.val) :
    term q A z l i = q (z, l, i) * A i j := by
  rw [term, sum_eq_single j, ite_eq_left he]
  · intro k _ hk
    have : i.val + k.val ≠ z.val := by omega
    rw [ite_eq_right this]
  · simp

private theorem sample_active (q : Slot d → ℂ) (A : CMat d)
    (z : Fin (2 * d + 1)) (l : Fin 3) :
    sample q A z l = ∑ i ∈ active A z.val, term q A z l i := by
  change (∑ i, term q A z l i) = _
  refine (sum_subset (subset_univ _) ?_).symm
  intro i _ hi
  apply sum_eq_zero
  intro j _
  by_cases he : i.val + j.val = z.val
  · have hz : A i j = 0 := by
      by_contra hn
      exact hi (mem_active.mpr ⟨j, hn, he⟩)
    simp [hz]
  · rw [ite_eq_right he]

private theorem budget_pos (d p z : ℕ) : 0 < budget d p z := by
  unfold budget
  split_ifs <;> decide

/-- An algebraically independent coefficient family has no vanishing
two-by-two minor in the first two tests of any one band. -/
private theorem minor_ne (hq : AlgebraicIndependent ℚ q) (z : Fin (2 * d + 1))
    {i x : Fin (d + 1)} (hix : i ≠ x) :
    q (z, 0, i) * q (z, 1, x) - q (z, 1, i) * q (z, 0, x) ≠ 0 := by
  intro he
  have he' : MvPolynomial.X (z, (0 : Fin 3), i) * MvPolynomial.X (z, (1 : Fin 3), x) =
      (MvPolynomial.X (z, (1 : Fin 3), i) * MvPolynomial.X (z, (0 : Fin 3), x) :
        MvPolynomial (Slot d) ℚ) := by
    apply hq
    simpa using sub_eq_zero.mp he
  let f : Slot d → ℚ := fun w => if w = (z, 0, i) then 0 else 1
  have hf := congrArg (MvPolynomial.eval f) he'
  simp [f, hix.symm] at hf

private theorem two_active (hq : AlgebraicIndependent ℚ q) (hv : Valid p q A)
    {z : ℕ} (hz : z ∈ supp A) : 2 ≤ (active A z).card := by
  obtain ⟨i, j, hn, he⟩ := mem_supp.mp hz
  let Z : Fin (2 * d + 1) := ⟨z, by omega⟩
  have hi : i ∈ active A z := mem_active.mpr ⟨j, hn, he⟩
  by_contra! h
  have hs : active A Z.val = {i} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
      (by rw [card_singleton]; omega)).symm
  have h0 := hv Z 0 (budget_pos _ _ _)
  rw [sample_active, hs, sum_singleton, term_at 0 (z := Z) he] at h0
  exact mul_ne_zero (hq.ne_zero _) hn h0

private theorem one_test (hq : AlgebraicIndependent ℚ q) (hv : Valid p q A)
    {z : ℕ} (hz : z ∈ supp A) (hc : (active A z).card ≤ 2) :
    budget d p z ≤ 1 := by
  obtain ⟨i, hi, x, hx, hix⟩ := one_lt_card.mp (two_active hq hv hz)
  obtain ⟨j, hn, he⟩ := mem_active.mp hi
  obtain ⟨y, _, hf⟩ := mem_active.mp hx
  let Z : Fin (2 * d + 1) := ⟨z, by omega⟩
  have hs : active A Z.val = {i, x} :=
    (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hi, singleton_subset_iff.mpr hx⟩)
      (by rw [card_pair hix]; exact hc)).symm
  have van (l : Fin 3) (hl : l.val < budget d p z) :
      q (Z, l, i) * A i j + q (Z, l, x) * A x y = 0 := by
    have h := hv Z l hl
    rw [sample_active, hs, sum_pair hix, term_at l (z := Z) he, term_at l (z := Z) hf] at h
    exact h
  by_contra! h
  apply mul_ne_zero (minor_ne hq Z hix) hn
  linear_combination q (Z, 1, x) * van 0 (budget_pos _ _ _) - q (Z, 0, x) * van 1 h

/-- A nonzero matrix respecting the reality condition and all tests,
of rank at most two, occupies the two exceptional interior bands. Every
occupied band has at least two nonzero positions in distinct rows. -/
theorem extremes {d p : ℕ} (hp : 0 < p) (hd : p < d) (q : Slot d → ℂ)
    (hq : AlgebraicIndependent ℚ q) (A : CMat d) (hr : A.rank ≤ 2)
    (hv : Valid p q A) (hc : ∀ i j, A i.rev j.rev = star (A i j)) (ha : A ≠ 0) :
    A.rank = 2 ∧ d+p ∈ supp A ∧ d-p ∈ supp A ∧
      ∀ z ∈ supp A, ∃ i j x y, A i j ≠ 0 ∧ A x y ≠ 0 ∧
        i.val+j.val=z ∧ x.val+y.val=z ∧ i ≠ x := by
  have hne : (supp A).Nonempty := by
    by_contra h
    apply ha
    ext i j
    by_contra hn
    exact h ⟨_, mem_supp.mpr ⟨i, j, hn, rfl⟩⟩
  have refl (z : ℕ) (hz : z ∈ supp A) : 2 * d - z ∈ supp A := by
    obtain ⟨i, j, hn, he⟩ := mem_supp.mp hz
    refine mem_supp.mpr ⟨i.rev, j.rev, ?_, ?_⟩
    · rw [hc, star_ne_zero]
      exact hn
    · rw [Fin.val_rev, Fin.val_rev]
      omega
  have pairs (z : ℕ) (hz : z ∈ supp A) : ∃ i j x y, A i j ≠ 0 ∧ A x y ≠ 0 ∧
      i.val + j.val = z ∧ x.val + y.val = z ∧ i ≠ x := by
    obtain ⟨i, hi, x, hx, hix⟩ := one_lt_card.mp (two_active hq hv hz)
    obtain ⟨j, hn, he⟩ := mem_active.mp hi
    obtain ⟨y, hm, hf⟩ := mem_active.mp hx
    exact ⟨i, j, x, y, hn, hm, he, hf, hix⟩
  let z := (supp A).max' hne
  have hz : z ∈ supp A := max'_mem _ _
  have hm : ∀ t ∈ supp A, t ≤ z := fun t ht => le_max' _ t ht
  have hle := active_le_rank hm
  have hge := two_active hq hv hz
  have hb := one_test hq hv hz (hle.trans hr)
  have hzmax : z = d + p := by
    have := hm _ (refl z hz)
    obtain ⟨i, j, x, y, _, _, he, hf, hix⟩ := pairs z hz
    unfold budget at hb
    split_ifs at hb <;> omega
  rw [hzmax] at hz
  have hmin := refl _ hz
  rw [show 2 * d - (d + p) = d - p by omega] at hmin
  exact ⟨le_antisymm hr (hge.trans hle), hz, hmin, pairs⟩

#print axioms extremes

end RA17.Bands
