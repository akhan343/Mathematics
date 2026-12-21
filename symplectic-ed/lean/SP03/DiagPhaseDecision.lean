module
public import SP03.DiagPhaseSection

/-! The remaining upper bounds for equation (14.6), with the geometric and certificate inputs made explicit. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 2500000

open DiagonalLoss Triple.Census Triple.FourSplit Module
variable {d : I → ℂ}

/-- A ray through just one specified point suffices for the non-strict bound. -/
theorem degree_lower (a : AlgebraicIndependent ℚ d) (p : Packets d)
    (t : ∀ X : Fiber d, Through d X.val) : 31392 ≤ edDegree 4 := by
  have c := regular a p
  obtain ⟨X⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (Reg d))).1
  obtain ⟨g,U,_,h,v,_,m⟩ := t ⟨X.val,X.property.1⟩
  have z : Nat.card (Reg d) + Nat.card (Esc U) ≤ edDegree 4 := (regular_add_poles h v).2
  omega

theorem sharp (a : AlgebraicIndependent ℚ d) (p : Packets d)
    (t : ∀ X : Fiber d, Through d X.val) (g : GenericCount 4 31392) :
    Finite (Fiber d) ∧ IsReduced (A d) ∧ finrank ℂ (A d) = 30976 ∧
    Nat.card (Fiber d) = 30976 ∧ loss d = 416 ∧ finrank ℂ (mirrorMinus d) = 750 := by
  obtain ⟨f,c⟩ := finite_at_target a p t g
  obtain ⟨l,k⟩ := (criterion a p t).mp g
  have h := (all_cases a f p (le_of_eq l.symm)).mp g
  obtain ⟨_,_,u,v,w,z,r⟩ := h
  have e := length_thirty_two a f
  have y := Census32.census a
  have L : Fiber d ≃ Reg d :=
    ⟨fun X => ⟨X.val,c X⟩,fun Y => ⟨Y.val,Y.property.1⟩,fun _ => rfl,fun _ => rfl⟩
  exact ⟨f,r,by omega,by rw [Nat.card_congr L]; omega,l,k⟩

theorem unique_case (a : AlgebraicIndependent ℚ d) (p : Packets d)
    (t : ∀ X : Fiber d, Through d X.val) (g : GenericCount 4 31392) (k : ℕ) :
    (loss d = 32*k ∧ finrank ℂ (mirrorMinus d) + k = 763) ↔ k = 13 := by
  obtain ⟨h,j⟩ := (criterion a p t).mp g
  omega

theorem upper_tests (a : AlgebraicIndependent ℚ d) (p : Packets d)
    (t : ∀ X : Fiber d, Through d X.val) :
    GenericCount 4 31392 ↔ loss d ≤ 416 ∧ finrank ℂ (mirrorMinus d) ≤ 750 := by
  constructor
  · intro g
    obtain ⟨h,j⟩ := (criterion a p t).mp g
    exact ⟨h.le,j.le⟩
  rintro ⟨l,m⟩
  have u := degree_lower a p t
  have k : 0 < finrank ℂ (A d) := by
    unfold loss at l
    omega
  let := Module.finite_of_finrank_pos k
  have f : Finite (Fiber d) := (Diagonal.finite_iff a).mpr inferInstance
  have e := Diagonal.degree_of_positive a ((Diagonal.finite_iff_positive a).mp f)
  rw [generic_iff_degree]
  omega

theorem equation_iff (a : AlgebraicIndependent ℚ d) (p : Packets d)
    (t : ∀ X : Fiber d, Through d X.val) {U : M}
    (j : AlgebraicIndependent ℚ (flat U)) (v : Flags.Choices U) :
    Merge.Integral v ↔ loss d ≤ 416 ∧ finrank ℂ (mirrorMinus d) ≤ 750 :=
  (Merge.Pack.integral_iff_degree j v).trans (upper_tests a p t)

end SP03.Series.DiagPhase
end
