module
public import SP03.FourSplitSieve

/-! Summing the cut identity on the finite exceptional locus alone. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

open scoped Classical
abbrev SplitSet (d : Idx 4 → ℂ) := {x : Fiber d // separated x.val}

theorem expand (X : M) :
    separated X ↔ ((((((single 0 X ∨ single 1 X) ∨ single 2 X) ∨ single 3 X) ∨ double 0 X) ∨
      double 1 X) ∨ double 2 X) := by
  simp only [separated,Fin.exists_fin_succ,Fin.exists_fin_zero,or_false]
  simp [or_assoc]

theorem expand_all (X : M) :
    full X ↔ (((single 0 X ∧ single 1 X) ∧ single 2 X) ∧ single 3 X) := by
  simp only [full,Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  simp [and_assoc]

theorem weight_bool (b : Bool) : b.toNat=weight (b=true) := by cases b <;> simp [weight]

theorem sum_rule (X : M) :
    weight (single 0 X)+weight (single 1 X)+weight (single 2 X)+weight (single 3 X)+
    weight (double 0 X)+weight (double 1 X)+weight (double 2 X)+6*weight (full X) =
    weight (separated X) + 2*(weight (single 0 X ∧ single 1 X)+weight (single 0 X ∧ single 2 X)+
    weight (single 0 X ∧ single 3 X)+weight (single 1 X ∧ single 2 X)+
    weight (single 1 X ∧ single 3 X)+weight (single 2 X ∧ single 3 X)) := by
  have h := patterns (decide (gap X 0 1)) (decide (gap X 0 2)) (decide (gap X 0 3))
    (decide (gap X 1 2)) (decide (gap X 1 3)) (decide (gap X 2 3))
  rw [expand_all,expand]
  simp only [tripleRule,weight_bool,Bool.and_eq_true,Bool.or_eq_true,pattern_iff] at h
  exact h

theorem finite_split (v : AlgebraicIndependent ℚ d) : Finite (SplitSet d) := by
  let F (i : Fin 4 ⊕ Fin 3) : M → Prop := Sum.elim single double i
  let A (i) := {x : Fiber d // F i x.val}
  have pos (i) : 0 < Nat.card (A i) := by
    change 0<count d (F i)
    rcases i with i|i
    · change 0<count d (single i)
      rw [(singleton v i).1]; decide
    · change 0<count d (double i)
      rw [(halves v i).1]; decide
  have hf (i) : Finite (A i) := (Nat.card_pos_iff.mp (pos i)).2
  let f : (Σ i, A i) → SplitSet d := fun ⟨i,x⟩ => ⟨x.val,by
    rcases i with i|i
    · exact Or.inl ⟨i,x.property⟩
    · exact Or.inr ⟨i,x.property⟩⟩
  apply Finite.of_surjective f
  rintro ⟨x,t⟩
  rcases t with ⟨i,h⟩|⟨i,h⟩
  · exact ⟨⟨.inl i,⟨x,h⟩⟩,rfl⟩
  · exact ⟨⟨.inr i,⟨x,h⟩⟩,rfl⟩

theorem weights [Fintype (SplitSet d)] (P : M → Prop) (c : ∀ X, P X → separated X) :
    (∑ x : SplitSet d, weight (P x.val.val))=count d P := by
  let e : {x : SplitSet d // P x.val.val} ≃ {x : Fiber d // P x.val} :=
    ⟨fun x => ⟨x.val.val,x.property⟩,fun x => ⟨⟨x.val,c _ x.property⟩,x.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [count,← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [weight]

end SP03.Triple.FourSplit
end
