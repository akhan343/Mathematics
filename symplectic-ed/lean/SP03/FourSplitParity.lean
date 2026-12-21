module
public import SP03.FourSplitExchange

/-! The two transpose sectors in the chosen character have equal dimension. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

open Module
def plus (d : I₄ → ℂ) := sector d ⊓ LinearMap.ker ((tau d).toLinearMap - LinearMap.id)
def minus (d : I₄ → ℂ) := sector d ⊓ LinearMap.ker ((tau d).toLinearMap + LinearMap.id)

theorem mem_plus {x : A d} : x ∈ plus d ↔ x ∈ sector d ∧ tau d x=x := by
  rw [plus,Submodule.mem_inf,LinearMap.mem_ker]
  exact and_congr_right fun _ => sub_eq_zero
theorem mem_minus {x : A d} : x ∈ minus d ↔ x ∈ sector d ∧ tau d x= -x := by
  rw [minus,Submodule.mem_inf,LinearMap.mem_ker]
  exact and_congr_right fun _ => eq_neg_iff_add_eq_zero.symm

theorem parity_inf (d : I₄ → ℂ) : plus d ⊓ minus d = ⊥ := by
  apply eq_bot_iff.mpr
  intro x h
  have a := (mem_plus.mp h.1).2
  have b := (mem_minus.mp h.2).2
  rw [Submodule.mem_bot]
  exact SP03.Odd.Action.cancel (eq_neg_iff_add_eq_zero.mp (a.symm.trans b))

theorem parity_sup (d : I₄ → ℂ) : plus d ⊔ minus d = sector d := by
  apply le_antisymm (sup_le inf_le_left inf_le_left)
  intro x h
  have y := tau_sector h
  have z : x + tau d x ∈ plus d :=
    mem_plus.mpr ⟨(sector d).add_mem h y,by rw [map_add,tau2,add_comm]⟩
  have w : x - tau d x ∈ minus d :=
    mem_minus.mpr ⟨(sector d).sub_mem h y,by rw [map_sub,tau2,neg_sub]⟩
  have u : (2:ℂ) • x ∈ plus d ⊔ minus d := by
    rw [two_smul]
    exact Submodule.mem_sup.mpr ⟨_,z,_,w,by abel⟩
  simpa only [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] using
    (plus d ⊔ minus d).smul_mem (2:ℂ)⁻¹ u

theorem Twist.rank_le (t : Twist d) [Module.Finite ℂ (A d)]
    (P Q : Submodule ℂ (A d)) (h : ∀ x ∈ P, t.changeOfSign x ∈ Q) :
    finrank ℂ P ≤ finrank ℂ Q := by
  let j : P →+ Q :=
    { toFun := fun x => ⟨_,h x x.property⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  have v : Function.Injective j := by
    intro x y r
    apply Subtype.ext
    exact (t.undo x).symm.trans ((congrArg t.rev.changeOfSign
      (congrArg (fun u : Q => u.val) r)).trans (t.undo y))
  have b := (finBasis ℂ P).linearIndependent.map_of_surjective_injectiveₛ
    t.f j t.f.surjective v (fun r x => Subtype.ext (t.scalar r x))
  simpa using b.fintype_card_le_finrank

theorem parity_dim (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    finrank ℂ (sector d)=2 * finrank ℂ (minus d) := by
  let := Series.Gauge.Plane.Pole.finite_length f
  obtain ⟨t⟩ := twist_exists v
  have k : finrank ℂ (plus d) = finrank ℂ (minus d) := by
    apply le_antisymm
    · apply t.rank_le
      intro x p
      obtain ⟨h,y⟩ := mem_plus.mp p
      exact mem_minus.mpr ⟨t.keeps h,by rw [t.reverses h,y]⟩
    apply t.rank_le
    intro x p
    obtain ⟨h,y⟩ := mem_minus.mp p
    exact mem_plus.mpr ⟨t.keeps h,by rw [t.reverses h,y,map_neg,neg_neg]⟩
  have e := Submodule.finrank_sup_add_finrank_inf_eq (plus d) (minus d)
  rwa [parity_sup,parity_inf,finrank_bot,add_zero,k,← two_mul] at e

end SP03.Triple.FourSplit
end
