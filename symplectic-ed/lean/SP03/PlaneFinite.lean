module
public import SP03.PlaneFibre

/-! The diagonal count is a finite integer in every dimension. A single upper bound suffices. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

variable {X Y D R : ComplexMat m} {A B E H : Frame m ℂ} {d : Idx m → ℂ}

variable {e : Idx 3 → ℂ} {r : ℕ}

theorem finite_diagonal (a : AlgebraicIndependent ℚ d) (h : r≤2) :
    Finite (Centre (diagonal d) r) := by
  let Z := Centre (diagonal d) r
  let u (i : Idx m × Idx m) (z : Z) := z.val i.1 i.2
  let R (i) := Set.range (u i)
  let : ∀ i, Finite ↥(R i) := fun i => (entries_finite a h i.1 i.2).to_subtype
  let f : Z → (∀ i, ↥(R i)) := fun z i => ⟨u i z,z,rfl⟩
  exact Finite.of_injective f (fun _ _ k =>
    Subtype.ext (Matrix.ext fun i j => congrArg Subtype.val (congrFun k (i,j))))

theorem finite_full (a : AlgebraicIndependent ℚ d) : Finite (FullSupport d) := by
  let := finite_diagonal a (le_refl 2)
  unfold FullSupport
  infer_instance

theorem diagonal_degree (a : AlgebraicIndependent ℚ d) (b : AlgebraicIndependent ℚ e) :
    Nat.card (Centre (diagonal d) 2) =
      12*m.choose 2+Nat.card (FullSupport e)*m.choose 3+128*m.choose 4 := by
  classical
  let := finite_full b
  let := Fintype.ofFinite (FullSupport e)
  obtain ⟨q⟩ := decomposition a b
  rw [Nat.card_congr q,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have u (k) : Fintype.card (choices m k)=m.choose k := by simp [choices]
  rw [u,u]
  ring

theorem diagonal_lower (a : AlgebraicIndependent ℚ d) :
    predicted m ≤ Nat.card (Centre (diagonal d) 2) := by
  let := finite_diagonal a (le_refl 2)
  obtain ⟨W,_,_,k⟩ := compact_region a
  obtain ⟨q⟩ := k.self_of_nhds
  rw [← Nat.card_fin (predicted m),← Nat.card_congr q]
  exact Nat.card_le_card_of_injective (fun z => z.val) Subtype.val_injective

theorem full_lower (b : AlgebraicIndependent ℚ e) : 80 ≤ Nat.card (FullSupport e) := by
  have h : 116 ≤ Nat.card (Centre (diagonal e) 2) := diagonal_lower b
  rw [diagonal_degree b b] at h
  norm_num [Nat.choose] at h
  omega

theorem upper_iff (hm : 3≤m) (b : AlgebraicIndependent ℚ e) :
    centreCount m 2=predicted m ↔ Nat.card (FullSupport e)≤80 := by
  rw [one_count hm b]
  constructor
  · rintro ⟨q⟩
    exact ((Nat.card_congr q).trans (Nat.card_fin _)).le
  · intro h
    let := finite_full b
    let := Fintype.ofFinite (FullSupport e)
    exact ⟨Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans
      (le_antisymm h (full_lower b)))⟩

end Pole

end SP03.Series.Gauge.Plane
end

