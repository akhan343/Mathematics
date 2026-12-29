module

public import RA17.C3.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Prescribing one or two entries for the corank-three tests

The change of scale multiplies every entry on band `z` by `u * β^z`.
Both factors are nonzero, and every complex band test is homogeneous.
The rescaled matrix need not respect the original conjugation rule.
-/

@[expose] public section
noncomputable section
namespace RA17.C3
variable {D : ℕ}

open Matrix Finset

private def scale (u β : ℂ) (A : Bands.CMat D) : Bands.CMat D :=
  Matrix.of fun i j => u * β ^ (idx i j).val * A i j

private lemma scale_rank {u β : ℂ} (hu : u ≠ 0) (hβ : β ≠ 0) (A : Bands.CMat D) :
    (scale u β A).rank = A.rank := by
  let L : Bands.CMat D := diagonal (fun i => u * β ^ i.val)
  let R : Bands.CMat D := diagonal (fun j => β ^ j.val)
  have hL : L.det ≠ 0 := by
    simp only [L, det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => mul_ne_zero hu (pow_ne_zero i.val hβ)
  have hR : R.det ≠ 0 := by
    simp only [R, det_diagonal]
    exact prod_ne_zero_iff.mpr fun j _ => pow_ne_zero j.val hβ
  have h : scale u β A = L * A * R := by
    ext i j
    simp only [scale, idx, L, R, of_apply, mul_diagonal, diagonal_mul, pow_add]
    ring
  rw [h, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hR,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hL]

private lemma scale_valid {q : Key D → ℂ} {A : Bands.CMat D} (hv : Valid q A)
    (u β : ℂ) : Valid q (scale u β A) := by
  intro z l hl
  calc
    sample q (scale u β A) z l = (u * β ^ z.val) * sample q A z l := by
      simp only [sample, scale, of_apply, Finset.mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split
      next he => rw [he]; ring
      next => rw [mul_zero]
    _ = 0 := by rw [hv z l hl, mul_zero]

private lemma scale_support {u β : ℂ} (hu : u ≠ 0) (hβ : β ≠ 0) (A : Bands.CMat D) :
    support (scale u β A) = support A := by
  ext z
  simp only [mem_support, scale, of_apply, ne_eq, mul_eq_zero, hu, pow_ne_zero _ hβ, false_or]

/-- A nonzero matrix supported on the central band can be scaled to
prescribe one nonzero entry. Otherwise symmetry of its occupied bands
allows two entries to be prescribed independently. -/
theorem rescale (A : Bands.CMat D) (q : Key D → ℂ) (hv : Valid q A) (h : A ≠ 0)
    (hsymm : ∀ z : Z D, z.rev ∈ support A ↔ z ∈ support A)
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ B : Bands.CMat D, B.rank = A.rank ∧ Valid q B ∧ support B = support A ∧
      (∃ i j, B i j = a) ∧ (¬ support A ⊆ {middle D} → ∃ i j, B i j = b) := by
  by_cases hc : support A ⊆ {middle D}
  · have hne : ∃ i j, A i j ≠ 0 := by
      by_contra! hn
      exact h (Matrix.ext hn)
    obtain ⟨i, j, hij⟩ := hne
    have hu := div_ne_zero ha hij
    refine ⟨scale (a / A i j) 1 A, scale_rank hu one_ne_zero A, scale_valid hv _ _,
      scale_support hu one_ne_zero A, ⟨i, j, ?_⟩, fun hn => (hn hc).elim⟩
    simp only [scale, of_apply, one_pow, mul_one, div_mul_cancel₀ _ hij]
  have pair : ∃ lo ∈ support A, ∃ hi ∈ support A, lo.val < hi.val := by
    obtain ⟨z, hz, hnc⟩ := Finset.not_subset.mp hc
    have hz' := (hsymm z).mpr hz
    have hne : z.val ≠ z.rev.val := by
      rw [Fin.val_rev]
      rw [mem_singleton, Fin.ext_iff] at hnc
      simp only [middle] at hnc
      omega
    rcases hne.lt_or_gt with hlt | hgt
    · exact ⟨z, hz, z.rev, hz', hlt⟩
    · exact ⟨z.rev, hz', z, hz, hgt⟩
  obtain ⟨lo, hlo, hi, hhi, hlt⟩ := pair
  obtain ⟨i, j, hij, hsum⟩ := mem_support.mp hlo
  obtain ⟨x, y, hxy, hsum'⟩ := mem_support.mp hhi
  let s := a / A i j
  let t := b / A x y
  have hs : s ≠ 0 := div_ne_zero ha hij
  have ht : t ≠ 0 := div_ne_zero hb hxy
  have hn : 0 < hi.val - lo.val := by omega
  obtain ⟨β, he⟩ := IsAlgClosed.exists_pow_nat_eq (t / s) hn
  have hβ : β ≠ 0 := by
    intro hz
    rw [hz, zero_pow hn.ne'] at he
    exact div_ne_zero ht hs he.symm
  let u := s / β ^ lo.val
  have hu : u ≠ 0 := div_ne_zero hs (pow_ne_zero _ hβ)
  have low : u * β ^ lo.val = s := div_mul_cancel₀ _ (pow_ne_zero _ hβ)
  have high : u * β ^ hi.val = t := by
    rw [show hi.val = lo.val + (hi.val - lo.val) by omega, pow_add, ← mul_assoc,
      low, he, mul_comm, div_mul_cancel₀ _ hs]
  refine ⟨scale u β A, scale_rank hu hβ A, scale_valid hv u β, scale_support hu hβ A,
    ⟨i, j, ?_⟩, fun _ => ⟨x, y, ?_⟩⟩
  · rw [scale, of_apply, hsum, low]
    exact div_mul_cancel₀ _ hij
  · rw [scale, of_apply, hsum', high]
    exact div_mul_cancel₀ _ hxy

#print axioms rescale

end RA17.C3

