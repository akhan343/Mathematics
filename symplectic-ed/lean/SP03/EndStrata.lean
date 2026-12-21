module
public import SP03.MaximalUnique
public import SP03.TwoStrata

/-! End strata of the rank decomposition. In maximal rank the central
equations alone suffice. The equivalence is the actual limit map. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {U Z : ComplexMat m} {X : Mat m F}

def Centre (U : ComplexMat m) (r : ℕ) := {Z // central U Z ∧ Z.rank = r}

theorem maximal_lift (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z)
    (l : Z.rank = m) : ∃! X, critical (rescaled U) X ∧ limit X = Z := by
  obtain ⟨x⟩ := maximal_exists a c l
  exact ⟨x.val,x.property,fun y h => congrArg Subtype.val
    ((maximal_unique a c l).elim (⟨y,h⟩ : Above U Z) x)⟩

theorem maximal_unramified (a : AlgebraicIndependent ℚ (flat U))
    (c : critical (rescaled U) X) (l : (limit X).rank = m) : lattice 1 X := by
  let x : Above U (limit X) := ⟨X,c,rfl⟩
  exact (periodic_iff x 1).mp ((maximal_unique a (central_at a c) l).elim _ _)

theorem maximal_equiv (a : AlgebraicIndependent ℚ (flat U)) :
    ∃ e : Stratum U m ≃ Centre U m, ∀ x, (e x).val = limit x.val := by
  let f : Stratum U m → Centre U m :=
    fun x => ⟨limit x.val,central_at a x.property.1,x.property.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have e : limit x.val = limit y.val := congrArg Subtype.val h
      obtain ⟨_,_,u⟩ := maximal_lift a (central_at a y.property.1) y.property.2
      exact Subtype.ext ((u x.val ⟨x.property.1,e⟩).trans (u y.val ⟨y.property.1,rfl⟩).symm)
    · intro z
      obtain ⟨x,⟨c,e⟩,_⟩ := maximal_lift a z.property.1 z.property.2
      exact ⟨⟨x,c,by rw [e,z.property.2]⟩,Subtype.ext e⟩
  exact ⟨Equiv.ofBijective f hf,fun _ => rfl⟩

theorem maximal_count (a : AlgebraicIndependent ℚ (flat U)) :
    Nonempty (Centre U m ≃ Fin (weight m m)) := by
  obtain ⟨e,_⟩ := maximal_equiv a
  obtain ⟨f⟩ := weight_spec a m
  exact ⟨e.symm.trans f⟩

theorem maximal_card (a : AlgebraicIndependent ℚ (flat U)) :
    Nat.card (Centre U m) = weight m m := by
  obtain ⟨e⟩ := maximal_count a
  rw [Nat.card_congr e,Nat.card_fin]

theorem rank_two_central_count {U : ComplexMat 2} (a : AlgebraicIndependent ℚ (flat U)) :
    Nonempty (Centre U 2 ≃ Fin 12) := by
  rw [← rank_two_weights.2.2]
  exact maximal_count a

theorem rank_two_unramified {U : ComplexMat 2} {X : Mat 2 F}
    (a : AlgebraicIndependent ℚ (flat U)) (c : critical (rescaled U) X) : lattice 1 X := by
  have b := rank_bound (central_at a c)
  by_cases e : (limit X).rank = 2
  · exact maximal_unramified a c e
  intro i j q n
  obtain ⟨k,p⟩ := first_two_unramified a c (by omega) i j q n
  refine ⟨(k:ℤ)-1,?_⟩
  push_cast
  linarith

theorem rank_four_final_reduction {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U))
    (d : ℕ) : GenericCount 4 d ↔
    d = 80 + weight 4 2 + weight 4 3 + Nat.card (Centre U 4) := by
  rw [maximal_card a,four_three_weights]

end SP03.Series
end
