module
public import SP03.TransverseSeparation

/-! All branches are Laurent series, with at most a simple pole. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {U Z P Q : ComplexMat m} {X : Mat m F}

theorem cuts (c : central U Z) :
    (∃ P, Cut (flipJ Z) P) ∧ (∃ Q, Cut (sharp (flipJ Z)) Q) := by
  obtain ⟨l,r⟩ := central_isotropic c
  exact ⟨exists_cut l r,exists_cut (by rw [sharp_sharp,r]) (by rw [sharp_sharp,l])⟩

theorem jet_injective (a : AlgebraicIndependent ℚ (flat U)) (Z : ComplexMat m) :
    Function.Injective (fun x : Above U Z => part 0 x.val) := by
  intro x y e
  have c := central_at a x.property.1
  rw [x.property.2] at c
  obtain ⟨⟨_,h⟩,⟨_,g⟩⟩ := cuts c
  have t (X : Mat m F) : part 1 (flipJ (scale X)) = flipJ (part 0 X) := by
    rw [part_flip_all,show (1:ℚ)=0+1 by norm_num,part_shift]
  change part 0 x.val = part 0 y.val at e
  apply transverse_injective a h g
  rw [transverse,transverse,t,t,e]

theorem all_unramified (a : AlgebraicIndependent ℚ (flat U)) (c : critical (rescaled U) X) :
    lattice 1 X := by
  let x : Above U (limit X) := ⟨X,c,rfl⟩
  apply (periodic_iff x 1).mp
  exact jet_injective a _ (show part 0 (turn.mapMatrix X) = part 0 X from turn_part X)

theorem laurent_support (a : AlgebraicIndependent ℚ (flat U)) (c : critical (rescaled U) X) :
    ∀ i j q, (X i j).coeff q ≠ 0 → ∃ k : ℕ, q+1 = (k:ℚ) := by
  intro i j q n
  have lower : 0 ≤ q+1 := by
    by_contra! t
    have u := integral_scale a c i j _ t
    change (HahnSeries.single (1:ℚ) (1:ℂ) * X i j).coeff (q+1) = 0 at u
    rw [HahnSeries.coeff_single_mul,add_sub_cancel_right,one_mul] at u
    exact n u
  obtain ⟨b,h⟩ := all_unramified a c i j q n
  rw [Nat.cast_one,one_mul] at h
  rw [h] at lower ⊢
  have y : 0 ≤ b+1 := by exact_mod_cast lower
  exact ⟨(b+1).toNat,by exact_mod_cast (Int.toNat_of_nonneg y).symm⟩

theorem two_coefficients (a : AlgebraicIndependent ℚ (flat U)) :
    Function.Injective (fun x : {X // critical (rescaled U) X} => (part (-1) x.val,part 0 x.val)) := by
  rintro ⟨X,c⟩ ⟨Y,d⟩ e
  have h (X : Mat m F) : limit X=part (-1) X := by
    unfold limit
    simpa only [neg_add_cancel] using part_shift X (-1)
  have k : limit X=limit Y := (h X).trans ((congrArg Prod.fst e).trans (h Y).symm)
  have b : (⟨X,c,k⟩ : Above U (limit Y)) = ⟨Y,d,rfl⟩ :=
    jet_injective a _ (congrArg Prod.snd e)
  exact Subtype.ext (congrArg (fun x : Above U (limit Y) => x.val) b)

end SP03.Series
end
