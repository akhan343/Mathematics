module
public import SP03.FlowFreeList
public import SP03.FlowFreeSound
public import SP03.FlowPoleCenters
public import SP03.FlowFreeOrbitCount

/-! From the full 314 certificates to free orbits at an independent diagonal. -/
@[expose] public section
noncomputable section
namespace SP03.FlowFree
open Matrix PrimeLift Triple.FourSplit.FlowOrbit
set_option maxHeartbeats 2500000

open Triple.FourSplit Series.DiagPhase.FlowPole
open Archive

set_option maxRecDepth 65000 in
set_option maxHeartbeats 45000000 in
theorem separated : centersOK point = true := by decide +kernel

theorem certified_family :
    ∃ X : Fin 314 → ComplexMat 4, (∀ i, Matching.Good (data d) (X i)) ∧
      (∀ i, ∀ j : Fin 3, X i (.inl 0) (.inl j.succ) ≠ 0) ∧
      (∀ i, X i (.inl 0) (.inr 3) ≠ 0) ∧
      Function.Injective (fun p : Fin 314 × Bool => (FlowFreeOrbit.spot (X p.1) p.2)^2) := by
  choose X h t using fun i => certify (good i)
  exact ⟨X,h,centers_ok X (fun k => approx (point k)) point (fun k => approx_re _) t separated⟩

theorem free_orbits {d : Idx 4 → ℂ} (v : AlgebraicIndependent ℚ d) :
    314 ≤ Census32.Z d := by
  obtain ⟨X,h,b,f,j⟩ := certified_family
  exact FlowFreeOrbit.lower X h b f j v

#print axioms free_orbits

end SP03.FlowFree
end
