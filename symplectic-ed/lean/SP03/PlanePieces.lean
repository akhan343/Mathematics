module
public import SP03.PlaneCut

/-! Exact support, compression and classification of all smaller supports over a diagonal. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


variable {n : ℕ} {d : Idx m → ℂ}

open scoped Classical in
def supportOf (X : ComplexMat m) : Finset (Fin m) := Finset.univ.filter (Hits X)
@[simp] theorem in_support (X : ComplexMat m) (i : Fin m) :
    i ∈ supportOf X ↔ Hits X i := by
  classical
  simp [supportOf]

theorem many_rows : Slice.Four.FourRows X ↔ 4 ≤ (supportOf X).card := by
  constructor
  · rintro ⟨S,h⟩
    rw [← choices_size S]
    exact Finset.card_le_card fun i t => (in_support X i).mpr (h ⟨_,t⟩)
  · intro l
    obtain ⟨S,h,t⟩ := Finset.le_card_iff_exists_subset_card.mp l
    exact ⟨⟨S,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,t⟩⟩,
      fun i => (in_support X i.val).mp (h i.property)⟩

def reindex (S : Finset (Fin m)) (h : S.card=n) : Fin n ↪ Fin m :=
  (Fintype.equivFinOfCardEq (α:=↥S) (by rw [Fintype.card_coe,h])).symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ S))

theorem ran_reindex (S : Finset (Fin m)) (h : S.card=n) (i : Fin m) :
    i ∈ Set.range (reindex S h) ↔ i ∈ S := by
  let e : Fin n ≃ ↥S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,h])).symm
  constructor
  · rintro ⟨j,rfl⟩; exact (e j).property
  · intro l
    obtain ⟨j,b⟩ := e.surjective ⟨i,l⟩
    exact ⟨j,congrArg Subtype.val b⟩

variable (f : Fin n ↪ Fin m)
theorem pair_index (i : Fin n) (b) : ii f (signIndex i b)=signIndex (f i) b := by cases b <;> rfl

theorem restrict_hit (i : Fin n) (Y : ComplexMat n) :
    Hits (extendBy f Y) (f i) ↔ Hits Y i := by
  constructor
  · rintro ⟨b,j,h⟩
    by_contra z
    apply h
    have v (t) : Y (signIndex i b) t=0 := by
      by_contra ne
      exact z ⟨b,t,ne⟩
    rw [← pair_index,extendBy,Matrix.mul_assoc,slot_at]
    simp [Matrix.mul_apply,v]
  · rintro ⟨b,j,t⟩
    refine ⟨b,ii f j,?_⟩
    rw [← pair_index]
    have q := congrArg (fun M => M (signIndex i b) j) (restrict_extend f Y)
    change ((slot f ℂ)ᵀ*extendBy f Y*slot f ℂ) (signIndex i b) j=_ at q
    rw [Matrix.mul_assoc,slot_T] at q
    simp only [Matrix.mul_apply,slot,of_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true] at q
    exact q.symm ▸ t

theorem no_other {Y : ComplexMat n} {i} (h : Hits (extendBy f Y) i) : i ∈ Set.range f := by
  obtain ⟨b,j,v⟩ := h
  by_contra l
  have z : signIndex i b ∉ Set.range (ii f) := by
    rintro ⟨k,t⟩
    apply l
    refine ⟨origin k,?_⟩
    rw [← origin_index i b,← t]
    cases k <;> rfl
  exact v (by rw [extendBy,Matrix.mul_assoc,slot_off _ _ _ z])

theorem proj_support (s : ∀ i, Hits X i → i ∈ Set.range f) : proj f * X=X := by
  rw [proj,Matrix.mul_assoc]
  ext i j
  by_cases h : i ∈ Set.range (ii f)
  · obtain ⟨k,rfl⟩ := h; rw [slot_at,slot_T]
  · rw [slot_off _ _ _ h]
    by_contra ne
    obtain ⟨l,b⟩ : ∃ l t, signIndex l t=i := by
      cases i with
      | inl i => exact ⟨i,true,rfl⟩
      | inr i => exact ⟨i,false,rfl⟩
    obtain ⟨t,rfl⟩ := b
    obtain ⟨k,rfl⟩ := s l ⟨t,j,Ne.symm ne⟩
    exact h ⟨_,pair_index f k t⟩

theorem support_cut (a : AlgebraicIndependent ℚ d) (c : central (diagonal d) X)
    (r : X.rank=2) (s : ∀ i, Hits X i → i ∈ Set.range f) :
    ∃ Y : Centre (diagonal (d ∘ ii f)) 2, extendBy f Y.val=X := by
  have z := on_both f c (distinct_data a).1 (proj_support f s)
  have h := (centre_iff (d:=d) f (restrictTo f X)).mp (by rwa [z])
  have k := extend_rank f (restrictTo f X)
  rw [z,r] at k
  exact ⟨⟨_,h,k.symm⟩,z⟩

theorem at_least_two (a : AlgebraicIndependent ℚ d) (c : central (diagonal d) X)
    (r : X.rank=2) : 2 ≤ (supportOf X).card := by
  let f := reindex (supportOf X) rfl
  obtain ⟨Y,_⟩ := support_cut f a c r (fun i h =>
    (ran_reindex _ rfl i).mpr ((in_support X i).mpr h))
  rw [← Y.property.2]
  exact rank_bound Y.property.1

end SP03.Series.Gauge.Plane
end

