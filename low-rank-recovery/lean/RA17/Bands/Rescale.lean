module

public import RA17.Bands.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Prescribing two entries on different bands

Multiplication of entry `(i,j)` by `u * β^(i+j)` rescales each band by
a common scalar. This preserves the full system of complex equations.
The resulting matrix need not satisfy the original reality condition.
-/

@[expose] public section
noncomputable section
namespace RA17.Bands

open Matrix Finset

variable {d p : ℕ}

private def changeScale (u β : ℂ) (A : CMat d) : CMat d :=
  Matrix.of fun i j => u * β ^ (i.val + j.val) * A i j

private theorem rank_changeScale {u β : ℂ} (hu : u ≠ 0) (hβ : β ≠ 0) (A : CMat d) :
    (changeScale u β A).rank = A.rank := by
  let L : CMat d := diagonal (fun i => u * β ^ i.val)
  let R : CMat d := diagonal (fun j => β ^ j.val)
  have hL : L.det ≠ 0 := by
    simp only [L, det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => mul_ne_zero hu (pow_ne_zero i.val hβ)
  have hR : R.det ≠ 0 := by
    simp only [R, det_diagonal]
    exact prod_ne_zero_iff.mpr fun j _ => pow_ne_zero j.val hβ
  have h : changeScale u β A = L * A * R := by
    ext i j
    simp only [changeScale, L, R, of_apply, mul_diagonal, diagonal_mul, pow_add]
    ring
  rw [h, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hR,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hL]

private theorem valid_changeScale {q : Slot d → ℂ} {A : CMat d} (hv : Valid p q A)
    (u β : ℂ) : Valid p q (changeScale u β A) := by
  intro z l hl
  calc
    sample q (changeScale u β A) z l = (u * β ^ z.val) * sample q A z l := by
      simp only [sample, changeScale, of_apply, Finset.mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split
      next he => rw [he]; ring
      next => rw [mul_zero]
    _ = 0 := by rw [hv z l hl, mul_zero]

private theorem supp_changeScale {u β : ℂ} (hu : u ≠ 0) (hβ : β ≠ 0) (A : CMat d) :
    supp (changeScale u β A) = supp A := by
  ext z
  simp only [mem_supp, changeScale, of_apply, ne_eq, mul_eq_zero, hu, pow_ne_zero _ hβ,
    false_or]

/-- Prescribe arbitrary nonzero values on the two occupied exceptional
bands. The rank and all homogeneous signed-band equations are unchanged. -/
theorem rescale {d p : ℕ} (hp : 0 < p) (hd : p < d) (q : Slot d → ℂ) (A : CMat d)
    (hr : A.rank = 2) (hv : Valid p q A) (h1 : d+p ∈ supp A) (h2 : d-p ∈ supp A)
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ B : CMat d, B.rank = 2 ∧ Valid p q B ∧ supp B = supp A ∧ (∀ i j, B i j ≠ 0 ↔ A i j ≠ 0) ∧
      (∃ i j, B i j = a) ∧ ∃ i j, B i j = b := by
  obtain ⟨i, j, hij, hsum⟩ := mem_supp.mp h1
  obtain ⟨x, y, hxy, hsum'⟩ := mem_supp.mp h2
  let s := a / A i j
  let t := b / A x y
  have hs : s ≠ 0 := div_ne_zero ha hij
  have ht : t ≠ 0 := div_ne_zero hb hxy
  have hn : 0 < 2 * p := by omega
  obtain ⟨β, he⟩ := IsAlgClosed.exists_pow_nat_eq (s / t) hn
  have hβ : β ≠ 0 := by
    intro hz
    rw [hz, zero_pow hn.ne'] at he
    exact div_ne_zero hs ht he.symm
  let u := t / β ^ (d - p)
  have hu : u ≠ 0 := div_ne_zero ht (pow_ne_zero _ hβ)
  have hneg : u * β ^ (d - p) = t := div_mul_cancel₀ _ (pow_ne_zero _ hβ)
  have hpos : u * β ^ (d + p) = s := by
    rw [show d + p = d - p + 2 * p by omega, pow_add, ← mul_assoc, hneg, he, mul_comm,
      div_mul_cancel₀ _ ht]
  refine ⟨changeScale u β A, (rank_changeScale hu hβ A).trans hr, valid_changeScale hv u β,
    supp_changeScale hu hβ A, ?_, ⟨i, j, ?_⟩, x, y, ?_⟩
  · intro k l
    simp only [changeScale, of_apply, ne_eq, mul_eq_zero, hu, pow_ne_zero _ hβ, false_or]
  · rw [changeScale, of_apply, hsum, hpos]
    exact div_mul_cancel₀ _ hij
  · rw [changeScale, of_apply, hsum', hneg]
    exact div_mul_cancel₀ _ hxy

#print axioms rescale

end RA17.Bands
