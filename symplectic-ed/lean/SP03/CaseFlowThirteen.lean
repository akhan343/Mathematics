module
public import SP03.CaseFlowThrough
public import SP03.CaseFlowSum

/-! Case thirteen from the two bundle comparisons and the local diagonal estimates. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge DiagonalLoss Triple.Census Triple.FourSplit Module
set_option maxHeartbeats 2600000
variable {d : I → ℂ}

def Thirteen (d : I → ℂ) :=
  Finite (Fiber d) ∧ IsReduced (A d) ∧ finrank ℂ (A d) = 30976 ∧
  Nat.card (Fiber d) = 30976 ∧ loss d = 416 ∧ finrank ℂ (mirrorMinus d) = 750 ∧
  Census32.U d=8 ∧ Census32.V d=27 ∧ Census32.W d=20 ∧ Census32.Z d=314 ∧
  (∀ k : ℕ, (loss d = 32*k ∧ finrank ℂ (mirrorMinus d) + k = 763) ↔ k=13) ∧
  (∀ (g : F ≃+* ℂ) (U : HF), over (diagonal d) U →
    AlgebraicIndependent ℚ (flat (g.mapMatrix U)) → Nat.card (Esc U) = 416)

/-- The upper bound may have one unit of slack by parity. -/
theorem from_ceiling (a : AlgebraicIndependent ℚ d) (p : Packets d) (h : LocalPoles d)
    (b : edDegree 4 ≤ 31393) :
    GenericCount 4 31392 ∧ Thirteen d := by
  have t := through_all a h
  have l := degree_lower a p t
  obtain ⟨n,y⟩ := degree_even (m:=4) (by decide)
  have g : GenericCount 4 31392 := generic_iff_degree.mpr (by omega)
  obtain ⟨f,r,z,j,v,k⟩ := sharp a p t g
  obtain ⟨_,_,u,o,w,i,_⟩ := (all_cases a f p (le_of_eq v.symm)).mp g
  exact ⟨g,f,r,z,j,v,k,u,o,w,i,unique_case a p t g,fun _ _ e m =>
    (loss_eq_poles f e m).symm.trans v⟩

/-- The global inputs compare symbolic leading terms to signed indices.
The local inputs are the four orbit estimates and the uniform pole estimate. -/
theorem case_thirteen (a : AlgebraicIndependent ℚ d) (p : Packets d) (h : LocalPoles d)
    (j : Merge.Localizes 3) (k : Merge.Localizes 4) :
    GenericCount 4 31392 ∧ Thirteen d ∧
    (∀ (w : Odd.Recursion.Weights 3), AlgebraicIndependent ℚ w →
      Odd.Recursion.remainder w = 14608) ∧
    (∀ (U : M), AlgebraicIndependent ℚ (flat U) →
      ∀ v : Flags.Choices U, Merge.Integral v) ∧
    ¬(∀ m, 1 ≤ m → GenericCount m (prediction m)) := by
  have b := Merge.degree_from_localization j k
  obtain ⟨g,t⟩ := from_ceiling a p h (by omega)
  exact ⟨g,t,fun _ i => (Odd.Recursion.four i).mp g,fun _ u v =>
    (Merge.Pack.integral_iff_degree u v).mpr g,SP03.incompatible g⟩

/-- Under the same global and orbit inputs a single independent ray with the
listed leading terms gives a complete parametrization on that ray, even
without the uniform pole estimate. -/
theorem ray_complete {V : M} (a : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (p : Packets d) (w : Witnesses d V) (j : Merge.Localizes 3) (k : Merge.Localizes 4) :
    Exhaustive d V ∧ ∃ e : Reg d ≃ Bdd (ray d V), ∀ X, part 0 (e X).val.val = X.val :=
  split_ray a p w (generic_iff_degree.mpr (Merge.degree_from_localization j k))

end SP03.Series.DiagPhase
end
