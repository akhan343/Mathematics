import RA17.Bands
import RA17.Seven
import RA17.Pencils

/-! Converting bounds to subspaces with a specified dimension, including
the two improvements in size seven and the rank-one pencil in size ten. -/
namespace RA17
open Module

theorem attained_iff_le_M {d c k : ℕ} : Attained d c k ↔ k ≤ M d c := by
  constructor
  · rintro ⟨W,h,rfl⟩
    exact dim_le_M h
  intro hk
  obtain ⟨W,hW,hf⟩ := attained_M d c
  have h : finrank ℝ (Fin k → ℝ) ≤ finrank ℝ W := by
    rw [hf,finrank_pi,Fintype.card_fin]
    exact hk
  obtain ⟨j,hj⟩ := finrank_le_iff_exists_linearMap.mp h
  let L := W.subtype.comp j
  refine ⟨L.range,?_,?_⟩
  · rintro X ⟨x,rfl⟩ hn
    exact hW _ (j x).property hn
  · rw [LinearMap.finrank_range_of_inj (show Function.Injective L from
        W.subtype_injective.comp hj),finrank_pi,Fintype.card_fin]

theorem space_of_bound {d r k : ℕ} (hr : 2*r < d) (hk : k ≤ d^2)
    (h : mu d r ≤ d^2-k) : Attained d (d-2*r) k := by
  rw [mu_eq_sq_sub_M hr] at h
  rw [attained_iff_le_M]
  omega

theorem seven_rank_three : Attained 7 5 26 :=
  space_of_bound (d:=7) (r:=1) (by decide) (by decide) Bands.mu_seven

theorem seven_rank_five : Attained 7 3 10 :=
  space_of_bound (d:=7) (r:=2) (by decide) (by decide) Seven.mu_seven_two

theorem ten_rank_three : Attained 10 8 65 :=
  space_of_bound (d:=10) (r:=1) (by decide) (by decide) Bands.mu_ten

#print axioms attained_iff_le_M
#print axioms space_of_bound
#print axioms seven_rank_three
#print axioms seven_rank_five
#print axioms ten_rank_three
end RA17
