module

public import RA17.C3.Defs
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Moment tests for patterns in general size

The highest nonzero band after the chosen pair of permutations is a
triangular pivot set. Its cardinality is at most the rank. Vanishing
moments in the original row indices exclude any such small set.
-/

@[expose] public section
noncomputable section
namespace RA17.C3
variable {D : ℕ}

open Finset Matrix
open scoped Classical

variable {U V : Perm D} {A : Bands.CMat D} {z : Z D} {S : Finset (Fin (D+1) × Fin (D+1))}

private lemma row_inj
    (he : ∀ x ∈ S, idx (U x.1) (V x.2) = z) :
    Function.Injective (fun x : S => x.val.1) := by
  intro x y h
  apply Subtype.ext
  refine Prod.ext h (V.injective (Fin.ext ?_))
  have hx := congrArg Fin.val (he x.val x.property)
  have hy := congrArg Fin.val (he y.val y.property)
  change x.val.1 = y.val.1 at h
  simp only [idx,h] at hx hy
  omega

private lemma card_le_rank
    (he : ∀ x ∈ S, idx (U x.1) (V x.2) = z)
    (hne : ∀ x ∈ S, A x.1 x.2 ≠ 0)
    (hm : ∀ i j, A i j ≠ 0 → idx (U i) (V j) ≤ z) :
    S.card ≤ A.rank := by
  let row : S → Fin (D+1) := fun x => x.val.1
  let col : S → Fin (D+1) := fun x => x.val.2
  let ord : LinearOrder S := LinearOrder.lift' (U ∘ row) (U.injective.comp (row_inj he))
  have hu : @Matrix.IsUpperTriangular S ℂ _ ord.toLT (A.submatrix row col) := by
    intro x y h
    change (U (row y)).val < (U (row x)).val at h
    by_contra hn
    have hb := Fin.le_def.mp (hm (row x) (col y) hn)
    have hc := congrArg Fin.val (he y.val y.property)
    change (U (row y)).val + (V (col y)).val = z.val at hc
    change (U (row x)).val + (V (col y)).val ≤ z.val at hb
    omega
  have hd : (A.submatrix row col).det ≠ 0 := by
    rw [det_of_isUpperTriangular hu]
    exact prod_ne_zero_iff.mpr (fun x _ => hne _ x.property)
  have hr := rank_submatrix_le A row col
  rw [rank_of_det_ne_zero hd, Fintype.card_coe] at hr
  exact hr

private lemma no_active
    (he : ∀ x ∈ S, idx (U x.1) (V x.2) = z)
    (hne : ∀ x ∈ S, A x.1 x.2 ≠ 0)
    (hm : ∀ l : ℕ, l < S.card → ∑ x ∈ S, ((x.1.val : ℂ)^l)*A x.1 x.2 = 0) :
    ¬S.Nonempty := by
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let f (j : Fin S.card) : ℂ := (e j).val.1.val
  let v (j : Fin S.card) : ℂ := A (e j).val.1 (e j).val.2
  have hf : Function.Injective f := by
    intro j k h
    apply e.injective
    apply row_inj he
    apply Fin.ext
    exact Nat.cast_injective (R := ℂ) h
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro i
    let g (x : Fin (D+1) × Fin (D+1)) := ((x.1.val : ℂ)^i.val)*A x.1 x.2
    calc
      _ = ∑ x : S, g x.val := Fintype.sum_equiv e _ _ (fun j => mul_comm _ _)
      _ = ∑ x ∈ S, g x := sum_coe_sort _ _
      _ = 0 := hm i.val i.isLt
  rintro ⟨x,hx⟩
  apply hne x hx
  have hh := congrFun hv (e.symm ⟨x,hx⟩)
  simpa only [v,Equiv.apply_symm_apply,Pi.zero_apply] using hh

/-- No rank-at-most-(D-2) matrix supported on the original bands in T
can survive all the prescribed permuted-band moment tests except zero. -/
theorem moments_zero (U V : Perm D) (T : Finset (Z D)) (A : Bands.CMat D)
    (hr : A.rank ≤ D-2) (hs : support A ⊆ T)
    (h : ∀ (z : Z D) (l : ℕ), l < min (D-2) (band U V T z).card →
      moment U V T A z l = 0) : A = 0 := by
  let P := univ.filter (fun x : Fin (D+1) × Fin (D+1) => A x.1 x.2 ≠ 0)
  let O := P.image (fun x => idx (U x.1) (V x.2))
  have occ (i j) (hn : A i j ≠ 0) : idx (U i) (V j) ∈ O :=
    mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩
  ext i j
  by_contra hn
  have hD : O.Nonempty := ⟨_,occ i j hn⟩
  let z := O.max' hD
  let S := (band U V T z).filter fun x => A x.1 x.2 ≠ 0
  have he (x) (hx : x ∈ S) : idx (U x.1) (V x.2) = z :=
    (mem_filter.mp (mem_filter.mp hx).1).2.2
  have hne (x) (hx : x ∈ S) : A x.1 x.2 ≠ 0 := (mem_filter.mp hx).2
  have hm (u v) (ha : A u v ≠ 0) : idx (U u) (V v) ≤ z := le_max' _ _ (occ _ _ ha)
  have hc : S.card ≤ min (D-2) (band U V T z).card :=
    le_min ((card_le_rank he hne hm).trans hr) (card_filter_le _ _)
  have hex : S.Nonempty := by
    obtain ⟨x,hx,hz⟩ := mem_image.mp (show z ∈ O from max'_mem O hD)
    have ha : A x.1 x.2 ≠ 0 := (mem_filter.mp hx).2
    have ht : idx x.1 x.2 ∈ T := hs (mem_support.mpr ⟨_,_,ha,rfl⟩)
    exact ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht,hz⟩,ha⟩⟩
  refine no_active he hne ?_ hex
  intro l hl
  rw [← h z l (hl.trans_le hc)]
  apply sum_filter_of_ne
  intro x _ hn
  exact right_ne_zero_of_mul hn

#print axioms moments_zero

end RA17.C3
