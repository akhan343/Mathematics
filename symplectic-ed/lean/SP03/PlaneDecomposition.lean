module
public import SP03.PlaneEnumerate

/-! The whole diagonal fibre from one triple, with no finiteness assumption on that triple. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


variable {d : Idx m → ℂ} {e : Idx 3 → ℂ}

theorem partition (a : AlgebraicIndependent ℚ d) :
    Nonempty (Centre (diagonal d) 2 ≃ ((Piece d 2 ⊕ Piece d 3) ⊕ Wide d)) := by
  let f : Piece d 2 ⊕ Piece d 3 → Centre (diagonal d) 2 := Sum.elim Subtype.val Subtype.val
  let g : Wide d → Centre (diagonal d) 2 := fun x => ⟨x.val,x.property.1,x.property.2.1⟩
  have i : Function.Injective f := by
    apply Matching.disjoint_sum Subtype.val_injective Subtype.val_injective
    intro x y t
    have h := x.property
    rw [t,y.property] at h
    contradiction
  have j : Function.Injective g := fun _ _ t => Subtype.ext (congrArg (fun z : Centre (diagonal d) 2 => z.val) t)
  have k : Function.Injective (Sum.elim f g) := by
    apply Matching.disjoint_sum i j
    intro z y h
    have t : 4 ≤ (supportOf (g y).val).card := many_rows.mp y.property.2.2
    rw [← h] at t
    rcases z with z|z <;> change 4 ≤ (supportOf z.val.val).card at t <;>
      rw [z.property] at t <;> omega
  have l : Function.Surjective (Sum.elim f g) := by
    intro z
    have b := at_least_two a z.property.1 z.property.2
    by_cases u : 4 ≤ (supportOf z.val).card
    · exact ⟨.inr ⟨z.val,z.property.1,z.property.2,many_rows.mpr u⟩,rfl⟩
    by_cases v : (supportOf z.val).card=2
    · exact ⟨.inl (.inl ⟨z,v⟩),rfl⟩
    · exact ⟨.inl (.inr ⟨z,by omega⟩),rfl⟩
  exact ⟨(Equiv.ofBijective _ ⟨k,l⟩).symm⟩

/-- An exact decomposition of *all* rank-two centres at one independent diagonal.
The three-pair set may be taken at any independent diagonal of size six. -/
theorem decomposition (a : AlgebraicIndependent ℚ d) (b : AlgebraicIndependent ℚ e) :
    Nonempty (Centre (diagonal d) 2 ≃
      ((choices m 2 × Fin 12) ⊕ (choices m 3 × FullSupport e)) ⊕ Fin (128*m.choose 4)) := by
  obtain ⟨q⟩ := partition a
  obtain ⟨u⟩ := piece_equiv (n:=2) a (fun _ i => two_full i rfl)
  obtain ⟨v⟩ := piece_equiv (n:=3) a (fun _ i => full_change i b)
  obtain ⟨w⟩ := wide_exact a
  exact ⟨q.trans ((u.sumCongr v).sumCongr w)⟩

theorem fixed_triples (a : AlgebraicIndependent ℚ d) (b : AlgebraicIndependent ℚ e)
    (hm : 3 ≤ m) : ExactAt (diagonal d) ↔ Nonempty (FullSupport e ≃ Fin 80) := by
  classical
  obtain ⟨g⟩ := decomposition a b
  have h (k) : Fintype.card (choices m k)=m.choose k := by simp [choices]
  constructor
  · rintro ⟨q⟩
    have pos : 0 < Fintype.card (choices m 3) := by rw [h]; exact Nat.choose_pos hm
    obtain ⟨S⟩ := Fintype.card_pos_iff.mp pos
    let f : FullSupport e → Fin (predicted m) := fun z => q (g.symm (.inl (.inr (S,z))))
    have inj : Function.Injective f := by
      intro x y t
      exact (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj (g.symm.injective (q.injective t))))).2
    let := Fintype.ofInjective f inj
    have u := (Fintype.card_congr (g.symm.trans q)).trans (Fintype.card_fin _)
    simp only [Fintype.card_sum,Fintype.card_prod,h,Fintype.card_fin,predicted] at u
    refine ⟨Fintype.equivFinOfCardEq ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.choose_pos hm)
    rw [Nat.mul_comm (m.choose 3) 80]
    rw [Nat.mul_comm (m.choose 2) 12] at u
    omega
  · rintro ⟨q⟩
    let := Fintype.ofEquiv _ q.symm
    have p := Fintype.card_congr q
    rw [Fintype.card_fin] at p
    refine ⟨g.trans (Fintype.equivFinOfCardEq ?_)⟩
    simp only [Fintype.card_sum,Fintype.card_prod,h,p,Fintype.card_fin,predicted]
    ring

theorem all_rank_criterion (a : AlgebraicIndependent ℚ d) (b : AlgebraicIndependent ℚ e)
    (hm : 3 ≤ m) :
    centreCount m 2=predicted m ↔
      Nonempty (FullSupport e ≃ Fin 80) ∧ OftenBounded (diagonal d) := by
  rw [diagonal_criterion a (by omega),fixed_triples a b hm]

theorem last_triple {d : Idx 4 → ℂ} (a : AlgebraicIndependent ℚ d)
    (b : AlgebraicIndependent ℚ e) :
    centreCount 4 2=520 ↔ Nonempty (FullSupport e ≃ Fin 80) ∧ OftenBounded (diagonal d) :=
  all_rank_criterion a b (by decide)

end SP03.Series.Gauge.Plane
end

