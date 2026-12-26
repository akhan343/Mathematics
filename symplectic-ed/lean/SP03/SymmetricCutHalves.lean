module
public import SP03.SymmetricCutActions

/-! A semilinear automorphism that exchanges the two signs gives equal dimensions, even in a nonreduced algebra. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
open PrimeFiber PrimeLift
set_option maxHeartbeats 2000000

open Module
variable {R : Type} [CommRing R] [Algebra ℂ R]
variable [Module.Finite ℂ R]
def negative (P : Submodule ℂ R) (f : R →ₐ[ℂ] R) :=
  P ⊓ LinearMap.ker (f.toLinearMap + LinearMap.id)

omit [Module.Finite ℂ R] in
theorem negative_mem {P : Submodule ℂ R} {f : R →ₐ[ℂ] R} {u : R} :
    u ∈ negative P f ↔ u ∈ P ∧ f u = -u := by
  rw [negative,Submodule.mem_inf,LinearMap.mem_ker]
  exact and_congr_right fun _ => eq_neg_iff_add_eq_zero.symm

theorem halves (P : Submodule ℂ R) (f : R →ₐ[ℂ] R)
    (inv : ∀ y, f (f y) = y) (stable : ∀ y ∈ P, f y ∈ P)
    (g : ℂ ≃+* ℂ) (t : R →+* R) (inj : Function.Injective t)
    (scalar : ∀ c, t (algebraMap ℂ R c) = algebraMap ℂ R (g c))
    (keep : ∀ y ∈ P, t y ∈ P) (reverse : ∀ y ∈ P, f (t y) = -t (f y)) :
    finrank ℂ P = 2 * finrank ℂ (negative P f) := by
  let B := P ⊓ LinearMap.ker (f.toLinearMap - LinearMap.id)
  let C := negative P f
  have inB {y : R} : y ∈ B ↔ y ∈ P ∧ f y = y := by
    unfold B
    rw [Submodule.mem_inf,LinearMap.mem_ker]
    exact and_congr_right fun _ => sub_eq_zero
  have le (D E : Submodule ℂ R) (h : ∀ y ∈ D, t y ∈ E) : finrank ℂ D ≤ finrank ℂ E := by
    let j : D →+ E :=
      { toFun := fun y => ⟨_,h y y.property⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
    have v : Function.Injective j :=
      fun _ _ e => Subtype.ext (inj (congrArg (fun u : E => u.val) e))
    have a (r : ℂ) (y : D) : j (r • y) = g r • j y := by
      apply Subtype.ext
      change t (r • y.val) = g r • t y.val
      rw [Algebra.smul_def,Algebra.smul_def,map_mul,scalar]
    have b := (finBasis ℂ D).linearIndependent.map_of_surjective_injectiveₛ g j g.surjective v a
    simpa using b.fintype_card_le_finrank
  have eq : finrank ℂ B = finrank ℂ C := by
    apply le_antisymm
    · apply le
      intro y hy
      obtain ⟨p,q⟩ := inB.mp hy
      exact negative_mem.mpr ⟨keep _ p,by rw [reverse _ p,q]⟩
    · apply le
      intro y hy
      obtain ⟨p,q⟩ := negative_mem.mp hy
      exact inB.mpr ⟨keep _ p,by rw [reverse _ p,q,map_neg,neg_neg]⟩
  have dis : B ⊓ C=⊥ := by
    apply eq_bot_iff.mpr
    intro y h
    have u := (inB.mp h.1).2
    have w := (negative_mem.mp h.2).2
    exact Odd.Action.cancel (eq_neg_iff_add_eq_zero.mp (u.symm.trans w))
  have cov : B ⊔ C=P := by
    apply le_antisymm (sup_le inf_le_left inf_le_left)
    intro y h
    have k := stable _ h
    have z : y + f y ∈ B :=
      inB.mpr ⟨P.add_mem h k,by rw [map_add,inv,add_comm]⟩
    have w : y - f y ∈ C :=
      negative_mem.mpr ⟨P.sub_mem h k,by rw [map_sub,inv,neg_sub]⟩
    have u : (2:ℂ) • y ∈ B ⊔ C := by
      rw [two_smul]
      exact Submodule.mem_sup.mpr ⟨_,z,_,w,by abel⟩
    simpa only [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] using
      (B ⊔ C).smul_mem (2:ℂ)⁻¹ u
  have e := Submodule.finrank_sup_add_finrank_inf_eq B C
  rw [cov,dis,finrank_bot,add_zero,eq,← two_mul] at e
  exact e

end SP03.SymmetricCut
end
