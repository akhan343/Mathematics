module
public import SP03.DiagPoleEscape
public import SP03.DiagLossInitial
public import SP03.DiagSectorBudget
public import SP03.PackComparison

/-! The no-loss specialization fails. The uncorrected character dimension is incompatible with (14.6). -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPole
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 2500000

open Triple.FourSplit Triple.Census Module DiagonalLoss Odd.Recursion
variable {d : I → ℂ}

theorem strict (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    2 ≤ loss d ∧ 6978 + 32 * finrank ℂ (mirrorMinus d) ≤ edDegree 4 ∧
    (GenericCount 4 31392 → finrank ℂ (mirrorMinus d) ≤ 762 ∧
      32 ≤ loss d ∧ 32 ∣ loss d) :=
  pole_consequences v f (not_integral v)

theorem every_ray (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) {V : M ℂ}
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat V))) :
    2 ≤ Nat.card (Esc (BoundaryRoute.input d (mono 1 V))) := by
  rw [← count_four d f (mono_low 1 V) one_pos (by rw [part_mono]; exact h)]
  exact (strict v f).1

theorem lower_of_large (v : AlgebraicIndependent ℚ d) (b : 763 ≤ finrank ℂ (mirrorMinus d)) :
    31394 ≤ edDegree 4 := by
  have f := (Diagonal.finite_iff_positive v).mpr (by omega)
  have k := (strict v f).2.1
  omega

theorem excludes_763 (v : AlgebraicIndependent ℚ d) (g : GenericCount 4 31392) :
    finrank ℂ (mirrorMinus d) ≤ 762 := by
  by_contra! a
  have k := lower_of_large v a
  rw [generic_iff_degree] at g
  omega

theorem incompatible (v : AlgebraicIndependent ℚ d) (b : finrank ℂ (mirrorMinus d)=763)
    {U : M ℂ} (a : AlgebraicIndependent ℚ (flat U)) (c : Flags.Choices U) :
    ¬ Merge.Integral c := by
  intro i
  have k := excludes_763 v ((Merge.Pack.integral_iff_degree a c).mp i)
  omega

theorem corrected_target (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    GenericCount 4 31392 ↔ ∃ k : ℕ, 1 ≤ k ∧ finrank ℂ (mirrorMinus d) + k = 763 ∧
      loss d = 32*k := by
  have e := Diagonal.degree_of_positive v ((Diagonal.finite_iff_positive v).mp f)
  have b := (strict v f).1
  rw [generic_iff_degree]
  constructor
  · intro g
    exact ⟨loss d / 32,by omega⟩
  rintro ⟨k,p,q,r⟩
  omega

theorem packet_target (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    (a : Diagonal.PacketBounds d) (g : GenericCount 4 31392) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 16 ∧ finrank ℂ (mirrorMinus d) + k = 763 ∧ loss d = 32*k ∧
      747 + Diagonal.defect d ≤ finrank ℂ (mirrorMinus d) ∧
      Nat.card (Diagonal.Singular d) ≤ 224 ∧ (nilradical (A d))^15=0 := by
  have h := (strict v f).1
  obtain ⟨⟨b,_⟩,_,_,_,_,_,n,l,_⟩ := Diagonal.positive_loss v f a (by omega) g
  obtain ⟨k,p,q,r⟩ := (corrected_target v f).mp g
  exact ⟨k,p,by omega,q,r,b,n,l⟩

end SP03.Series.DiagPole
end
