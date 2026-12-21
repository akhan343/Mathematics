module
public import SP03.OddBlock

/-! The fixed locus at the ten-entry specialization has at most 2,176 matrices. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open Series.Gauge.Plane.Pole Matching Triple.Census
namespace Split
variable {U : ComplexMat 4}

abbrev Sol {m : ℕ} (V : ComplexMat m) := {Y // critical V Y}

theorem in_low_rank {m : ℕ} (n : m ≤ 3) {V : ComplexMat m} {S : Set (Entry m)}
    (r : Sample S V) (keep : ∀ i, (i,i)∈S) :
    Finite (Sol V) ∧ Nat.card (Sol V) ≤ edDegree m := by
  let d (i) := V i i
  have f : AlgebraicIndependent ℚ d :=
    r.independent.comp (fun i => ⟨(i,i),keep i⟩) (fun _ _ e =>
      congrArg (fun p : S => p.val.1) e)
  have b : ClearAt S (diagonal d) := by
    intro X c g h t
    apply sparse_clear f X c g h
    intro i j z
    rcases (position_iff i j).mp z with e|e
    · subst j; exact t i i (keep i)
    · exact ((Nat.not_le_of_lt ((Pencil.halfIdx i).isLt.trans_le n)) e.1).elim
  have w : ∀ i j, (i,j)∉S → diagonal d i j=0 := by
    intro i j g
    exact diagonal_apply_ne _ (fun e => g (e ▸ keep i))
  let l := sample_finite r (sample_integral r (sample_clear r b w))
  obtain ⟨m',p⟩ := coordinate_specialization r b w
  let := m'
  let := l
  let e := (Finite.equivFin (Sol V)).symm
  refine ⟨l,?_⟩
  rw [← p]
  exact interpolation_bound (fun i => (e i).val) (Subtype.val_injective.comp e.injective)
    (fun i => (e i).property)

theorem small {m : ℕ} (n : m ≤ 3) (a : Sample Cut.support U)
    (k : Idx m → Idx 4) (u : Function.Injective k) :
    Finite (Sol (U.submatrix k k)) ∧ Nat.card (Sol (U.submatrix k k)) ≤ edDegree m := by
  let S : Set (Entry m) := {i | (k i.1,k i.2) ∈ Cut.support}
  let j (i : S) : ↥Cut.support := ⟨(k i.val.1,k i.val.2),i.property⟩
  have v : Function.Injective j := by
    intro x y e
    have t : (k x.val.1,k x.val.2)=(k y.val.1,k y.val.2) := congrArg Subtype.val e
    exact Subtype.ext (Prod.ext (u (Prod.mk.inj t).1) (u (Prod.mk.inj t).2))
  apply in_low_rank (S:=S) n _ (fun i => Cut.kept (k i))
  exact ⟨fun i h g => a.off (k i) (k h) g,a.independent.comp j v⟩

theorem small_left (a : Sample Cut.support U) :
    Finite (Sol (first U)) ∧ Nat.card (Sol (first U)) ≤ 4 := by
  simpa only [rank_one_degree,first] using small (by decide : 1≤3) a L
    ((both perm).injective.comp ((mergeIdx 1 3).injective.comp Sum.inl_injective))

theorem small_right (a : Sample Cut.support U) :
    Finite (Sol (tail U)) ∧ Nat.card (Sol (tail U)) ≤ 544 := by
  simpa only [Triple.Triangle.ed_three,tail] using small (by decide : 3≤3) a H
    ((both perm).injective.comp ((mergeIdx 1 3).injective.comp Sum.inr_injective))

theorem placed_critical {V X : ComplexMat (1+3)} :
    critical (place perm V) (place perm X) ↔ critical V X := by
  have t (A : ComplexMat (1+3)) : place perm Aᵀ=(place perm A)ᵀ := rfl
  rw [polynomial_system,polynomial_system]
  unfold Sp skew residual
  exact and_congr
    (by conv_rhs => rw [← (place perm).injective.eq_iff]
        simp only [map_mul,t,place_std])
    (by conv_rhs => rw [← (place perm).injective.eq_iff]
        simp only [t,map_mul,map_neg,map_sub,place_std])

theorem separate {X : ComplexMat 4} (h : aligned U) (g : aligned X) (k : critical U X) :
    critical (first U) (first X) ∧ critical (tail U) (tail X) := by
  rw [← join_parts h,← join_parts g,glue,glue,placed_critical] at k
  rw [polynomial_system,Sp,skew,residual,← block_std,block_sub,block_tr,block_tr,
    block_mul,block_mul,block_mul,block_mul,block_tr,block_neg,block_inj,block_inj] at k
  exact ⟨polynomial_system.mpr ⟨k.1.1,k.2.1⟩,polynomial_system.mpr ⟨k.1.2,k.2.2⟩⟩

theorem upper (a : Sample Cut.support U) (h : aligned U) : Nat.card (signs h).Fix ≤ 2176 := by
  obtain ⟨x,l⟩ := small_left a
  obtain ⟨y,r⟩ := small_right a
  let := x
  let := y
  have g (i : (signs h).Fix) : aligned i.val.val := (turn_iff _).mp i.property
  have k (i : (signs h).Fix) := separate h (g i) (Triple.Asym.zero_iff.mpr i.val.property)
  let f (i : (signs h).Fix) : Sol (first U) × Sol (tail U) := (⟨_,(k i).1⟩,⟨_,(k i).2⟩)
  have inj : Function.Injective f := by
    intro i j e
    apply Subtype.ext; apply Subtype.ext
    rw [← join_parts (g i),← join_parts (g j)]
    exact congrArg (fun z : Sol (first U) × Sol (tail U) => glue z.1.val z.2.val) e
  apply (Nat.card_le_card_of_injective _ inj).trans
  rw [Nat.card_prod]
  exact Nat.mul_le_mul l r

end Split

end SP03.Odd
