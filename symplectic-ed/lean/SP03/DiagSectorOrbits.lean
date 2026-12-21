module
public import SP03.DiagSectorFinite

/-! Any failure of finiteness of the fiber forces infinite-dimensionality of the joint character. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.Diagonal
open Matrix Matching Census PrimeLift PrimeFiber Module
variable {d : I₄ → ℂ} {n : ℕ}

set_option maxHeartbeats 500000 in
theorem large_set [Infinite (Fiber d)] (v : AlgebraicIndependent ℚ d) (n : ℕ) :
    ∃ x : Fin n → Fiber d,
    Function.Injective fun k : Fin n × Masks => spin k.2 (x k.1).val := by
  classical
  let := finite_split v
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i.1⟩
  | succ n ih =>
    obtain ⟨x,h⟩ := ih
    let P := Set.range (fun y : SplitSet d => y.val.val)
    let Q := Set.range (fun k : Fin n × Masks => spin k.2 (x k.1).val)
    have w : (P ∪ Q).Finite := (Set.finite_range _).union (Set.finite_range _)
    have b : (Subtype.val ⁻¹' (P ∪ Q) : Set (Fiber d)).Finite :=
      w.preimage Subtype.val_injective.injOn
    obtain ⟨y,z⟩ := b.exists_notMem
    have a : loose y.val := (free_iff _).mpr (fun g => z (Or.inl ⟨⟨y,g⟩,rfl⟩))
    have sq : ∀ g : Masks, g+g=0 := by decide +kernel
    have exc (g t : Masks) (i : Fin n) : spin g y.val ≠ spin t (x i).val := by
      intro r
      apply z
      refine Or.inr ⟨(i,g+t),?_⟩
      change spin (g+t) (x i).val=y.val
      rw [spin_add,← r,← spin_add,sq,spin_zero]
    refine ⟨Fin.cons y x,?_⟩
    rintro ⟨i,g⟩ ⟨j,t⟩ k
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero,Fin.cons_succ] at k
    · have d : g+t=0 := a _ (by rw [spin_add,← k,← spin_add,sq,spin_zero])
      rw [add_right_cancel (d.trans (sq t).symm)]
    · exact (exc g t _ k).elim
    · exact (exc t g _ k.symm).elim
    · rename_i i j
      exact congrArg (fun l : Fin n × Masks => (l.1.succ,l.2)) (h (a₁:=(i,g)) (a₂:=(j,t)) k)

theorem finite_of_sector (v : AlgebraicIndependent ℚ d) (f : Module.Finite ℂ (sector d)) :
    Finite (Fiber d) := by
  by_contra! h
  obtain ⟨x,t⟩ := large_set v (finrank ℂ (sector d)+1)
  have k := orbit_bound x t
  omega

open Series.Gauge.Plane.Pole

theorem finite_iff (v : AlgebraicIndependent ℚ d) :
    Finite (Fiber d) ↔ Module.Finite ℂ (mirrorMinus d) := by
  constructor
  · intro h; let := finite_length h; infer_instance
  exact fun f => finite_of_sector v (finite_sector v f)

theorem finite_of_pos (v : AlgebraicIndependent ℚ d)
    (f : 0<finrank ℂ (mirrorMinus d)) : Finite (Fiber d) :=
  (finite_iff v).mpr (Module.finite_of_finrank_pos f)

theorem lower (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    28 ≤ finrank ℂ (mirrorMinus d) := by
  let := finite_length f
  have k := interpolation_bound (fun u : Fin (Nat.card (Reg d)) =>
    ((Finite.equivFin (Reg d)).symm u).val)
    (Subtype.val_injective.comp (Finite.equivFin (Reg d)).symm.injective)
    (U:=diagonal d) (fun u => ((Finite.equivFin (Reg d)).symm u).property.1)
  have h := (reg_bounds v).1
  have a := length_thirty_two v f
  change Nat.card (Reg d) ≤ finrank ℂ (A d) at k
  omega

theorem finite_iff_positive (v : AlgebraicIndependent ℚ d) :
    Finite (Fiber d) ↔ 0<finrank ℂ (mirrorMinus d) :=
  ⟨fun f => lt_of_lt_of_le (by decide) (lower v f),finite_of_pos v⟩

theorem degree_of_positive (v : AlgebraicIndependent ℚ d) (f : 0<finrank ℂ (mirrorMinus d)) :
    edDegree 4=6976+32*finrank ℂ (mirrorMinus d)+loss d := by
  have h := finite_of_pos v f
  have g : finrank ℂ (A d) ≤ edDegree 4 := length_le_degree h
  have w := length_thirty_two v h
  unfold loss; omega

end SP03.Triple.FourSplit.Diagonal
end
