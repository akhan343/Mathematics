module
public import MF31.SevenGraph
import all MF31.FiveRows
import all MF31.Dsmall

/-! # The five-row test with a single column outside the set -/
@[expose] public section
namespace MF31.SevenGraph
open Matrix Finset
noncomputable section
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {r : ℝ} {J : Finset (Fin n)}

private theorem large (h : IsP A) (hn : ∀ i ∈ J, ∀ j ∈ J, 0 ≤ A i j)
    (ht : ∀ i, A i i < r) (ht2 : ∀ i j, i ≠ j → A i i + A j j < r) {v : J → ℝ} (hv : ∃ i : J, 0 < v i)
    (he : ∀ j : Fin n, ∑ i : J, v i * A i j =
      ∑ i : J, v i * (if (i : Fin n) = j then r else 0)) :
    2 < (Finset.univ.filter (fun i : J => 0 < v i)).card := by
  let P := Finset.univ.filter (fun i : J => 0 < v i)
  have he' (j : J) : v j * r ≤ ∑ i ∈ P, v i * A i j := by
    have hvj : ∑ i : J, v i * A i j = v j * r := by
      rw [he]
      simp [mul_ite]
    rw [← hvj]
    apply Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ P)
    intro i _ hi
    exact mul_nonpos_of_nonpos_of_nonneg (by simpa [P] using hi) (hn i i.property j j.property)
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
    rw [hi,Finset.sum_singleton] at hei
    exact (not_lt.mpr hei) (mul_lt_mul_of_pos_left (ht i) hvi)
  · obtain ⟨i,j,hij,hs⟩ := Finset.card_eq_two.mp h2
    have hvi := hp i (by simp [hs])
    have hvj := hp j (by simp [hs])
    have hei := he' i
    have hej := he' j
    rw [hs,Finset.sum_pair hij] at hei hej
    have hd := ht2 i j (fun e => hij (Subtype.ext e))
    have hi : v i * A j j < v j * A j i := by
      linarith only [hei, mul_lt_mul_of_pos_left hd hvi]
    have hj : v j * A i i < v i * A i j := by
      linarith only [hej, mul_lt_mul_of_pos_left hd hvj]
    have hdet := FiveRows.pair h (show (i : Fin n) ≠ j from fun e => hij (Subtype.ext e))
    have hmul := mul_lt_mul_of_pos_left hdet (mul_pos hvi hvj)
    have hcontra := mul_lt_mul_of_pos_right hi (mul_pos hvj (DSmall.diag_pos h i))
    have hcontra' := mul_le_mul_of_nonneg_left hj.le (mul_nonneg hvj.le (hn j j.property i i.property))
    linarith only [hmul,hcontra,hcontra']


private theorem found (h : IsP A) (hn : ∀ i ∈ J, ∀ j ∈ J, 0 ≤ A i j)
    (ht : ∀ i, A i i < r) (ht2 : ∀ i j, i ≠ j → A i i + A j j < r)
    (a k : Fin n) (ha : a ∉ J) (hh : ∀ i ∈ J, 0 ≤ A i a)
    (hp : ∀ i ∈ J, i ≠ k → 0 < A i a) {v : J → ℝ} (hv : v ≠ 0)
    (he : ∀ j : Fin n, ∑ i : J, v i * A i j =
      ∑ i : J, v i * (if (i : Fin n) = j then r else 0)) :
    ∃ i : J, 0 < v i := by
  by_contra! h0
  have he' (j : Fin n) : ∑ i : J, (-v) i * A i j =
      ∑ i : J, (-v) i * (if (i : Fin n) = j then r else 0) := by
    simp only [Pi.neg_apply,neg_mul, Finset.sum_neg_distrib,he j]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hi' : v i < 0 := lt_of_le_of_ne (h0 i) hi
  have hcard := large h hn ht ht2 ⟨i,neg_pos.mpr hi'⟩ he'
  obtain ⟨j,hj,hne⟩ : ∃ j : J, 0 < (-v) j ∧ j.val ≠ k := by
    by_contra! hno
    have hc : (Finset.univ.filter (fun j : J => 0 < (-v) j)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i h1 j h2
      exact Subtype.ext ((hno i (mem_filter.mp h1).2).trans (hno j (mem_filter.mp h2).2).symm)
    omega
  have hna (i : J) : i.val ≠ a := fun e => ha (e ▸ i.property)
  have hsum : 0 < ∑ i : J, (-v) i * A i a :=
    sum_pos' (fun i _ => mul_nonneg (neg_nonneg.mpr (h0 i)) (hh i i.property))
      ⟨j,mem_univ _,mul_pos hj (hp j j.property hne)⟩
  rw [he' a] at hsum
  simp [hna] at hsum

theorem no_five_weak (A : Matrix (Fin n) (Fin n) ℝ) (h : IsP A) (r : ℝ)
    (rk : (A - r • 1).rank ≤ 4) (J : Finset (Fin n)) (hc : J.card = 5)
    (hn : ∀ i ∈ J, ∀ j ∈ J, 0 ≤ A i j)
    (a k : Fin n) (ha : a ∉ J) (hh : ∀ i ∈ J, 0 ≤ A i a)
    (hp : ∀ i ∈ J, i ≠ k → 0 < A i a)
    (ht : ∀ i, A i i < r) (ht2 : ∀ i j, i ≠ j → A i i + A j j < r) : False := by
  obtain ⟨v,hv,he⟩ := FiveRows.kernel rk hc
  have he' (j : Fin n) : ∑ i : J, (-v) i * A i j =
      ∑ i : J, (-v) i * (if (i : Fin n) = j then r else 0) := by
    simp only [Pi.neg_apply,neg_mul, Finset.sum_neg_distrib,he j]
  have h1 := large h hn ht ht2 (found h hn ht ht2 a k ha hh hp hv he) he
  have h2 := large h hn ht ht2 (found h hn ht ht2 a k ha hh hp (neg_ne_zero.mpr hv) he') he'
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


local notation "V" => Fin 7
local notation "M" => Matrix V V ℝ

theorem no_cover (A : M) (h : IsP A) (r z : ℝ)
    (rk : (A - r • 1).rank ≤ 4) (hz : 0 < z) (ha : ∀ i, z < A i i)
    (ht : A.trace < r + 5*z) (J : Finset V) (hc : J.card = 5)
    (hn : ∀ i ∈ J, ∀ j ∈ J, 0 ≤ A i j)
    (a k : V) (he : a ∉ J) (hh : ∀ i ∈ J, 0 ≤ A i a)
    (hp : ∀ i ∈ J, i ≠ k → 0 < A i a) : False := by
  have ht' (i j : V) (hne : i ≠ j) : A i i + A j j < r := by
    have hcard : ({i,j} : Finset V)ᶜ.card = 5 := by
      rw [card_compl,card_pair hne,Fintype.card_fin]
    have heq := sum_add_sum_compl ({i,j} : Finset V) (fun i => A i i)
    rw [sum_pair hne] at heq
    change A i i + A j j + _ = A.trace at heq
    have hle := sum_le_sum (s := ({i,j} : Finset V)ᶜ) (fun i _ => (ha i).le)
    rw [sum_const,hcard,nsmul_eq_mul,Nat.cast_ofNat] at hle
    linarith
  refine no_five_weak A h r rk J hc hn a k he hh hp ?_ ht'
  intro i
  obtain ⟨j,hj⟩ := exists_ne i
  linarith [ht' i j (Ne.symm hj),ha j]

end
end MF31.SevenGraph
