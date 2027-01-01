module

public import MF31.Dsmall
public import Mathlib.LinearAlgebra.Matrix.Rank
import all MF31.Dsmall

/-!
# A five-row obstruction to a large eigenspace

Five nonnegative rows with a positive entry leaving the set in each row
cannot support a left eigenvector for an eigenvalue larger than the sum
of their diagonal entries. The proof uses just the order-two principal
minors and the smaller of the two strict sign classes.
-/

@[expose] public section
namespace MF31
open Matrix
noncomputable section

namespace FiveRows
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
  {J : Finset (Fin n)}

private theorem pair (h : IsP A) {i j : Fin n} (hne : i ≠ j) :
    A i j * A j i < A i i * A j j := by
  let e : Fin 2 ↪ Fin n := ⟨![i,j], by
    intro a b he
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hne]⟩
  have hp := DSmall.minor_pos h e
  rw [Matrix.det_fin_two] at hp
  exact sub_pos.mp hp

private theorem kernel (rk : (A - r • 1).rank ≤ 4) (hc : J.card = 5) :
    ∃ v : J → ℝ, v ≠ 0 ∧ ∀ j : Fin n,
      ∑ i : J, v i * A i j = ∑ i : J, v i * (if (i : Fin n) = j then r else 0) := by
  let M := (A - r • 1).submatrix (fun i : J => i.val) id
  have hn : ¬ Function.Injective (fun v => v ᵥ* M) := by
    intro hv
    have hle : M.rank ≤ 4 :=
      (Matrix.rank_submatrix_le (A - r • 1) (fun i : J => i.val) id).trans rk
    rw [(Matrix.vecMul_injective_iff.mp hv).rank_matrix, Fintype.card_coe, hc] at hle
    contradiction
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x, y, he, hne⟩ := hn
  refine ⟨x-y, sub_ne_zero.mpr hne, fun j => ?_⟩
  have h0 : (x-y) ᵥ* M = 0 := by rw [sub_vecMul, he, sub_self]
  have hj := congrFun h0 j
  simp only [M, Matrix.vecMul, dotProduct, submatrix_apply, id_eq, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    mul_sub, Finset.sum_sub_distrib, Pi.zero_apply, sub_eq_zero] at hj
  simpa only [mul_ite, mul_zero] using hj

private theorem positive (hn : ∀ i ∈ J, ∀ j, 0 ≤ A i j)
    (hp : ∀ i ∈ J, ∃ j ∉ J, 0 < A i j) {v : J → ℝ} (hv : v ≠ 0)
    (he : ∀ j : Fin n, ∑ i : J, v i * A i j =
      ∑ i : J, v i * (if (i : Fin n) = j then r else 0)) :
    ∃ i : J, 0 < v i := by
  by_contra! h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hi' : v i < 0 := lt_of_le_of_ne (h i) hi
  obtain ⟨j,hj,ha⟩ := hp i i.property
  have hj' (k : J) : (k : Fin n) ≠ j := fun e => hj (e ▸ k.property)
  have hneg : ∑ k : J, v k * A k j < 0 := by
    exact Finset.sum_neg' (fun k _ => mul_nonpos_of_nonpos_of_nonneg
      (h k) (hn k k.property j)) ⟨i,Finset.mem_univ _, mul_neg_of_neg_of_pos hi' ha⟩
  rw [he j] at hneg
  simp [hj'] at hneg

private theorem large (h : IsP A) (hn : ∀ i ∈ J, ∀ j, 0 ≤ A i j)
    (ht : ∑ i ∈ J, A i i < r) {v : J → ℝ} (hv : ∃ i : J, 0 < v i)
    (he : ∀ j : Fin n, ∑ i : J, v i * A i j =
      ∑ i : J, v i * (if (i : Fin n) = j then r else 0)) :
    2 < (Finset.univ.filter (fun i : J => 0 < v i)).card := by
  let P := Finset.univ.filter (fun i : J => 0 < v i)
  have hd : ∑ i ∈ P, A i i < r := by
    rw [← Finset.sum_coe_sort J (fun i => A i i)] at ht
    exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P)
      (fun i _ _ => hn i i.property i)) ht
  have he' (j : J) : v j * r ≤ ∑ i ∈ P, v i * A i j := by
    have hvj : ∑ i : J, v i * A i j = v j * r := by
      rw [he]
      simp [mul_ite]
    rw [← hvj]
    apply Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ P)
    intro i _ hi
    exact mul_nonpos_of_nonpos_of_nonneg (by simpa [P] using hi) (hn i i.property _)
  have hp (i : J) (hi : i ∈ P) : 0 < v i := (Finset.mem_filter.mp hi).2
  have hc : 0 < P.card := Finset.card_pos.mpr (by
    obtain ⟨i,hi⟩ := hv
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
  change 2 < P.card
  by_contra! hle
  rcases (show P.card = 1 ∨ P.card = 2 by omega) with h1|h2
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h1
    have hvi := hp i (by simp [hi])
    have hei := he' i
    rw [hi,Finset.sum_singleton] at hd hei
    exact (not_lt.mpr hei) (mul_lt_mul_of_pos_left hd hvi)
  · obtain ⟨i,j,hij,hs⟩ := Finset.card_eq_two.mp h2
    have hvi := hp i (by simp [hs])
    have hvj := hp j (by simp [hs])
    have hei := he' i
    have hej := he' j
    rw [hs,Finset.sum_pair hij] at hd hei hej
    have hi : v i * A j j < v j * A j i := by
      linarith only [hei, mul_lt_mul_of_pos_left hd hvi]
    have hj : v j * A i i < v i * A i j := by
      linarith only [hej, mul_lt_mul_of_pos_left hd hvj]
    have hdet := pair h (show (i : Fin n) ≠ j from fun e => hij (Subtype.ext e))
    have hmul := mul_lt_mul_of_pos_left hdet (mul_pos hvi hvj)
    have hcontra := mul_lt_mul_of_pos_right hi (mul_pos hvj (DSmall.diag_pos h i))
    have hcontra' := mul_le_mul_of_nonneg_left hj.le (mul_nonneg hvj.le (hn j j.property i))
    linarith only [hmul,hcontra,hcontra']

end FiveRows

/-- A rank bound forces a nonzero left eigenvector supported on the five
given rows. Nonnegativity and the order-two minors exclude that vector. -/
theorem no_five_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : IsP A) (r : ℝ)
    (_hr : 0 < r) (rk : (A - r • 1).rank ≤ 4) (J : Finset (Fin n)) (hc : J.card = 5)
    (hn : ∀ i ∈ J, ∀ j, 0 ≤ A i j) (hp : ∀ i ∈ J, ∃ j ∉ J, 0 < A i j)
    (ht : ∑ i ∈ J, A i i < r) : False := by
  obtain ⟨v,hv,he⟩ := FiveRows.kernel rk hc
  have he' (j : Fin n) : ∑ i : J, (-v) i * A i j =
      ∑ i : J, (-v) i * (if (i : Fin n) = j then r else 0) := by
    simp only [Pi.neg_apply,neg_mul, Finset.sum_neg_distrib,he j]
  have h1 := FiveRows.large h hn ht (FiveRows.positive hn hp hv he) he
  have h2 := FiveRows.large h hn ht (FiveRows.positive hn hp (neg_ne_zero.mpr hv) he') he'
  have hd : Disjoint (Finset.univ.filter (fun i : J => 0 < v i))
      (Finset.univ.filter (fun i : J => 0 < (-v) i)) :=
    Finset.disjoint_filter.mpr (by
      intro i _ hi
      exact not_lt_of_ge (neg_nonpos.mpr hi.le))
  have hu := Finset.card_le_univ
    ((Finset.univ.filter (fun i : J => 0 < v i)) ∪
      (Finset.univ.filter (fun i : J => 0 < (-v) i)))
  rw [Finset.card_union_of_disjoint hd,Fintype.card_coe,hc] at hu
  omega

end
end MF31
