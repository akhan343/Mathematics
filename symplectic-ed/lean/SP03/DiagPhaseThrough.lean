module
public import SP03.DiagPhaseVelocity

/-! An extra bounded branch through any singular point forces a strict inequality, even in an infinite fiber. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 2500000

open DiagonalLoss Triple.Census Triple.FourSplit Module
variable {d : I → ℂ} {X : M}

def Through (d : I → ℂ) (X : M) :=
  ∃ (g : F ≃+* ℂ) (U : Mat 4 F) (Y : Bdd U), over (diagonal d) U ∧
    AlgebraicIndependent ℚ (flat (g.mapMatrix U)) ∧
    part 0 Y.val.val = X ∧ 416 ≤ Nat.card (Esc U)

theorem extra (t : Through d X) (b : ¬Matching.Good d X) :
    Nat.card (Reg d) + 416 < edDegree 4 := by
  classical
  obtain ⟨g,U,Y,h,a,r,n⟩ := t
  obtain ⟨e⟩ := independent_equiv a
  let := Finite.of_equiv _ e.symm
  choose L l using lift_regular h
  have inj : Function.Injective L := by
    intro i j u
    apply Subtype.ext
    rw [← l,← l,u]
  have ns : ¬ Function.Surjective L := by
    intro z
    obtain ⟨i,rfl⟩ := z Y
    rw [l] at r
    subst X
    exact b i.property
  have u : Nat.card (Reg d) < Nat.card (Bdd U) := by
    let := Fintype.ofFinite (Reg d)
    let := Fintype.ofFinite (Bdd U)
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_not_surjective (show Reg d → Bdd U from L) inj ns
  have k := Nat.card_congr ((Equiv.sumCompl (fun Z : DiagonalLoss.Solutions U => low 0 Z.val)).trans e)
  rw [Nat.card_sum,Nat.card_fin] at k
  exact (Nat.add_lt_add_of_lt_of_le u n).trans_eq k

theorem finite_at_target (a : AlgebraicIndependent ℚ d) (p : Packets d)
    (t : ∀ X : Fiber d, Through d X.val) (g : GenericCount 4 31392) :
    Finite (Fiber d) ∧ ∀ X : Fiber d, Matching.Good d X.val := by
  have h (X : Fiber d) : Matching.Good d X.val := by
    by_contra k
    have y := extra (t X) k
    have z := regular a p
    rw [generic_iff_degree] at g
    omega
  exact ⟨Finite.of_injective (fun X : Fiber d => (⟨X.val,h X⟩ : Reg d))
    (fun _ _ k => Subtype.ext (congrArg (fun Y : Reg d => Y.val) k)),h⟩

theorem large_cases (a : AlgebraicIndependent ℚ d) (p : Packets d) (f : Finite (Fiber d)) :
    750+Diagonal.defect d ≤ finrank ℂ (mirrorMinus d) ∧
    (GenericCount 4 31392 → loss d ≤ 416) := by
  have k := Diagonal.character_count a f
  have h := Diagonal.degree_of_positive a ((Diagonal.finite_iff_positive a).mp f)
  unfold Census32.units at k
  obtain ⟨_,_,_,_⟩ := p
  rw [generic_iff_degree]
  omega

theorem criterion (a : AlgebraicIndependent ℚ d) (p : Packets d)
    (t : ∀ X : Fiber d, Through d X.val) :
    GenericCount 4 31392 ↔ loss d=416 ∧ finrank ℂ (mirrorMinus d)=750 := by
  constructor
  · intro g
    have f := (finite_at_target a p t g).1
    have c := (reg_bounds a).1
    obtain ⟨X⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (Reg d))).1
    obtain ⟨j,U,_,h,v,_,m⟩ := t ⟨X.val,X.property.1⟩
    rw [← loss_eq_poles f h v] at m
    exact ⟨((all_cases a f p m).mp g).1,((all_cases a f p m).mp g).2.1⟩
  rintro ⟨h,k⟩
  have u := Diagonal.degree_of_positive a (by omega)
  rw [generic_iff_degree]
  omega

end SP03.Series.DiagPhase
end
