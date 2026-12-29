module

public import Mathlib
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# A parameter count for matrices of rank two

A nonzero minor fixes a row basis. With respect to that basis each row has
two coordinates. Rotate each column of the two basis rows through a quarter
turn so that the matrix entries become determinants of pairs of vectors.
The zero pattern now records coincidences of projective directions. Two
coordinate vectors and their directions carry no free parameters.
-/

@[expose] public section
noncomputable section
namespace RA17.Bands

open Matrix Module

private structure Frame {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) where
  x : Fin n → ℂ
  y : Fin n → ℂ
  u : Fin n → ℂ
  v : Fin n → ℂ
  r : Fin n
  s : Fin n
  t : Fin n
  z : Fin n
  rs : r ≠ s
  first : x r = 1 ∧ y r = 0
  second : x s = 0 ∧ y s = 1
  cols : u t * v z - v t * u z ≠ 0
  entry : ∀ i j, A i j = x i * v j - y i * u j

private theorem exists_frame {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hr : A.rank = 2) :
    Nonempty (Frame A) := by
  obtain ⟨e, f, hd⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hr.ge
  let B := A.submatrix e id
  have hrank : B.rank = 2 := by
    have h := Matrix.rank_submatrix_le B id f
    change (A.submatrix e f).rank ≤ B.rank at h
    rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at h
    exact le_antisymm B.rank_le_height h
  have hspan : Submodule.span ℂ (Set.range B.row) = Submodule.span ℂ (Set.range A.row) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rw [finrank_span_range_row, finrank_span_range_row, hrank, hr]
  let r := e 0
  let s := e 1
  have hrs : r ≠ s := e.injective.ne (by decide)
  have hpair : Set.range B.row = {A.row r, A.row s} := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
  rw [hpair] at hspan
  have coord (i : Fin n) : ∃ x y : ℂ, (i = r → x = 1 ∧ y = 0) ∧
      (i = s → x = 0 ∧ y = 1) ∧ x • A.row r + y • A.row s = A.row i := by
    by_cases h : i = r
    · exact ⟨1, 0, by simp [h, hrs]⟩
    by_cases h' : i = s
    · exact ⟨0, 1, by simp [h', hrs.symm]⟩
    have hi : A.row i ∈ Submodule.span ℂ {A.row r, A.row s} := by
      rw [hspan]
      exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.mp hi
    exact ⟨x, y, by simp [h, h', hxy]⟩
  choose x y hx hy hxy using coord
  refine ⟨⟨x, y, fun j => -A s j, A.row r, r, s, f 0, f 1, hrs,
    hx r rfl, hy s rfl, ?_, ?_⟩⟩
  · rw [Matrix.det_fin_two] at hd
    convert hd using 1
    simp only [r, s, row_apply, Matrix.submatrix_apply]
    ring
  · intro i j
    have hij := congrFun (hxy i) j
    simpa [sub_eq_add_neg] using hij.symm

/-- The marker for the vertical direction avoids every finite slope in the data. -/
private def direction (w x y : ℂ) := if x = 0 then w else y / x

private def amplitude (x y : ℂ) := if x = 0 then y else x

private theorem direction_criterion {w x y u v : ℂ} (h₁ : w ≠ y / x) (h₂ : w ≠ v / u) :
    x * v - y * u ≠ 0 ↔
    (x ≠ 0 ∨ y ≠ 0) ∧ (u ≠ 0 ∨ v ≠ 0) ∧ direction w x y ≠ direction w u v := by
  by_cases hx : x = 0
  · by_cases hu : u = 0
    · simp [hx, hu, direction]
    · simp [hx, hu, direction, h₂]
  by_cases hu : u = 0
  · simp [hx, hu, direction, Ne.symm h₁]
  simp only [direction, ite_eq_right hx, ite_eq_right hu, or_iff_left_of_imp (fun _ => hx),
    or_iff_left_of_imp (fun _ => hu), and_iff_right hx, and_iff_right hu]
  rw [ne_eq, sub_eq_zero, ne_eq, div_eq_div_iff hx hu, mul_comm v x, eq_comm]

private theorem recover_coordinates {w x y : ℂ} {K : IntermediateField ℚ ℂ}
    (h : w ≠ y / x) (ham : amplitude x y ∈ K)
    (hdir : direction w x y ≠ w → direction w x y ∈ K) :
    x ∈ K ∧ y ∈ K := by
  by_cases hx : x = 0
  · simp only [amplitude, hx, ite_true] at ham
    exact ⟨hx.symm ▸ K.zero_mem, ham⟩
  rw [amplitude, ite_eq_right hx] at ham
  rw [direction, ite_eq_right hx] at hdir
  exact ⟨ham, by simpa [div_mul_cancel₀ _ hx] using K.mul_mem (hdir h.symm) ham⟩

private theorem erase_two {α : Type} [DecidableEq α] {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    ((S.erase a).erase b).card + 2 = S.card := by
  have hcard : 1 < S.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hne⟩
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hb⟩),
    Finset.card_erase_of_mem ha]
  omega

/-- A rank-two complex matrix admits projective labels on its nonzero rows
and columns. An entry on this rectangle is nonzero precisely when the two
labels differ. Each active row, active column and distinct label costs at
most one generator of the field of entries, with a saving of four from
normalizing the two pivot rows. -/
theorem chart {d : ℕ} (A : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) (hr : A.rank = 2) :
    ∃ (I J : Finset (Fin (d+1))) (a b : Fin (d+1) → ℂ) (S : Finset ℂ),
    2 ≤ (I.image a).card ∧ 2 ≤ (J.image b).card ∧
    (∀ i j, A i j ≠ 0 ↔ i ∈ I ∧ j ∈ J ∧ a i ≠ b j) ∧
    S.card + 4 ≤ I.card + J.card + (I.image a ∪ J.image b).card ∧
    ∀ i j, A i j ∈ IntermediateField.adjoin ℚ (S : Set ℂ) := by
  obtain ⟨F⟩ := exists_frame A hr
  obtain ⟨w, hw⟩ := Finset.exists_notMem
    (Finset.univ.image (fun i => F.y i / F.x i) ∪ Finset.univ.image (fun j => F.v j / F.u j))
  have hrow (i) : w ≠ F.y i / F.x i := fun he =>
    hw (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he.symm⟩))
  have hcol (j) : w ≠ F.v j / F.u j := fun he =>
    hw (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, he.symm⟩))
  have hw0 : w ≠ 0 := by simpa [F.first.1, F.first.2] using hrow F.r
  let I := Finset.univ.filter fun i => F.x i ≠ 0 ∨ F.y i ≠ 0
  let J := Finset.univ.filter fun j => F.u j ≠ 0 ∨ F.v j ≠ 0
  let a := fun i => direction w (F.x i) (F.y i)
  let b := fun j => direction w (F.u j) (F.v j)
  have hrs : F.r ∈ I := by simp [I, F.first.1]
  have hss : F.s ∈ I := by simp [I, F.second.2]
  have har : a F.r = 0 := by simp [a, direction, F.first.1, F.first.2]
  have has : a F.s = w := by simp [a, direction, F.second.1]
  have ha0 : 0 ∈ I.image a := Finset.mem_image.mpr ⟨F.r, hrs, har⟩
  have haw : w ∈ I.image a := Finset.mem_image.mpr ⟨F.s, hss, has⟩
  have hI : 2 ≤ (I.image a).card := Finset.one_lt_card.mpr ⟨w, haw, 0, ha0, hw0⟩
  have hJ : 2 ≤ (J.image b).card := by
    obtain ⟨ht, hz, hn⟩ := (direction_criterion (hcol F.t) (hcol F.z)).mp F.cols
    have ht' : F.t ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    have hz' : F.z ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
    exact Finset.one_lt_card.mpr ⟨_, Finset.mem_image_of_mem b ht',
      _, Finset.mem_image_of_mem b hz', hn⟩
  have support (i j) : A i j ≠ 0 ↔ i ∈ I ∧ j ∈ J ∧ a i ≠ b j := by
    rw [F.entry, direction_criterion (hrow i) (hcol j)]
    simp only [I, J, a, b, Finset.mem_filter, Finset.mem_univ, true_and]
  -- The amplitudes of the two pivot rows are one. Zero and the vertical
  -- direction require no slope parameters.
  let R := ((I.erase F.r).erase F.s).image fun i => amplitude (F.x i) (F.y i)
  let C := J.image fun j => amplitude (F.u j) (F.v j)
  let D := I.image a ∪ J.image b
  let L := (D.erase w).erase 0
  let S := R ∪ C ∪ L
  refine ⟨I, J, a, b, S, hI, hJ, support, ?_, ?_⟩
  · have hrc : R.card ≤ ((I.erase F.r).erase F.s).card := Finset.card_image_le
    have hcc : C.card ≤ J.card := Finset.card_image_le
    have hri := erase_two hrs hss F.rs
    have hlc : L.card + 2 = D.card :=
      erase_two (Finset.mem_union_left _ haw) (Finset.mem_union_left _ ha0) hw0
    have hsc : S.card ≤ R.card + C.card + L.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    change S.card + 4 ≤ I.card + J.card + D.card
    omega
  · let K := IntermediateField.adjoin ℚ (S : Set ℂ)
    have gen {x : ℂ} (hx : x ∈ S) : x ∈ K := IntermediateField.subset_adjoin ℚ _ hx
    have slope {x : ℂ} (hx : x ∈ D) (hn : x ≠ w) : x ∈ K := by
      by_cases hz : x = 0
      · exact hz.symm ▸ K.zero_mem
      apply gen
      exact Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨hz, Finset.mem_erase.mpr ⟨hn, hx⟩⟩)
    have row (i) (hi : i ∈ I) : amplitude (F.x i) (F.y i) ∈ K := by
      by_cases hir : i = F.r
      · simp [hir, amplitude, F.first.1]
      by_cases his : i = F.s
      · simp [his, amplitude, F.second.1, F.second.2]
      apply gen
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨his, Finset.mem_erase.mpr ⟨hir, hi⟩⟩, rfl⟩))
    have col (j) (hj : j ∈ J) : amplitude (F.u j) (F.v j) ∈ K := by
      apply gen
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, hj, rfl⟩))
    intro i j
    by_cases he : A i j = 0
    · exact he.symm ▸ K.zero_mem
    obtain ⟨hi, hj, _⟩ := (support i j).mp he
    obtain ⟨hx, hy⟩ := recover_coordinates (hrow i) (row i hi)
      (slope (Finset.mem_union_left _ (Finset.mem_image_of_mem a hi)))
    obtain ⟨hu, hv⟩ := recover_coordinates (hcol j) (col j hj)
      (slope (Finset.mem_union_right _ (Finset.mem_image_of_mem b hj)))
    rw [F.entry]
    exact K.sub_mem (K.mul_mem hx hv) (K.mul_mem hy hu)

#print axioms chart

end RA17.Bands
