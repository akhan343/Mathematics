module
public import SP03.FourSplitReverse

/-! The mirror halves of the transpose-odd character have equal length. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

open Module

def mirrorPlus (d : I₄ → ℂ) := minus d ⊓ LinearMap.ker ((mu d).toLinearMap - LinearMap.id)
def mirrorMinus (d : I₄ → ℂ) := minus d ⊓ LinearMap.ker ((mu d).toLinearMap + LinearMap.id)

theorem mem_mirrorPlus {x : A d} : x ∈ mirrorPlus d ↔ x ∈ minus d ∧ mu d x=x := by
  rw [mirrorPlus,Submodule.mem_inf,LinearMap.mem_ker]
  exact and_congr_right fun _ => sub_eq_zero
theorem mem_mirrorMinus {x : A d} : x ∈ mirrorMinus d ↔ x ∈ minus d ∧ mu d x= -x := by
  rw [mirrorMinus,Submodule.mem_inf,LinearMap.mem_ker]
  exact and_congr_right fun _ => eq_neg_iff_add_eq_zero.symm

theorem mirror_inf (d : I₄ → ℂ) : mirrorPlus d ⊓ mirrorMinus d = ⊥ := by
  apply eq_bot_iff.mpr
  intro x h
  have a := (mem_mirrorPlus.mp h.1).2
  have b := (mem_mirrorMinus.mp h.2).2
  rw [Submodule.mem_bot]
  exact SP03.Odd.Action.cancel (eq_neg_iff_add_eq_zero.mp (a.symm.trans b))

theorem mirror_sup (d : I₄ → ℂ) : mirrorPlus d ⊔ mirrorMinus d = minus d := by
  apply le_antisymm (sup_le inf_le_left inf_le_left)
  intro x h
  have y := mu_minus h
  have z : x + mu d x ∈ mirrorPlus d :=
    mem_mirrorPlus.mpr ⟨(minus d).add_mem h y,by rw [map_add,mu2,add_comm]⟩
  have w : x - mu d x ∈ mirrorMinus d :=
    mem_mirrorMinus.mpr ⟨(minus d).sub_mem h y,by rw [map_sub,mu2,neg_sub]⟩
  have u : (2:ℂ) • x ∈ mirrorPlus d ⊔ mirrorMinus d := by
    rw [two_smul]
    exact Submodule.mem_sup.mpr ⟨_,z,_,w,by abel⟩
  simpa only [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] using
    (mirrorPlus d ⊔ mirrorMinus d).smul_mem (2:ℂ)⁻¹ u

theorem Quarter.Lift.rank_le (t : Quarter.Lift d) [Module.Finite ℂ (A d)]
    (P Q : Submodule ℂ (A d)) (h : ∀ x ∈ P, t.shift x ∈ Q) :
    finrank ℂ P ≤ finrank ℂ Q := by
  let j : P →+ Q :=
    { toFun := fun x => ⟨_,h x x.property⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  have v : Function.Injective j := by
    intro x y r
    exact Subtype.ext (t.injective (congrArg (fun u : Q => u.val) r))
  have b := (finBasis ℂ P).linearIndependent.map_of_surjective_injectiveₛ
    t.f j t.f.surjective v (fun r x => Subtype.ext (t.scalar r x))
  simpa using b.fintype_card_le_finrank

theorem mirror_dim (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    finrank ℂ (minus d)=2 * finrank ℂ (mirrorMinus d) := by
  let := Series.Gauge.Plane.Pole.finite_length f
  obtain ⟨t⟩ := Quarter.lift_exists v
  have k : finrank ℂ (mirrorPlus d) = finrank ℂ (mirrorMinus d) := by
    apply le_antisymm
    · apply t.rank_le
      intro x p
      obtain ⟨h,y⟩ := mem_mirrorPlus.mp p
      exact mem_mirrorMinus.mpr ⟨t.keeps h,by rw [t.reverses h,y]⟩
    apply t.rank_le
    intro x p
    obtain ⟨h,y⟩ := mem_mirrorMinus.mp p
    exact mem_mirrorPlus.mpr ⟨t.keeps h,by rw [t.reverses h,y,map_neg,neg_neg]⟩
  have e := Submodule.finrank_sup_add_finrank_inf_eq (mirrorPlus d) (mirrorMinus d)
  rwa [mirror_sup,mirror_inf,finrank_bot,add_zero,k,← two_mul] at e

end SP03.Triple.FourSplit
end
