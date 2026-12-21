module
public import SP03.FlowOrbitVLabels
public import SP03.FlowOrbitV0
public import SP03.FlowOrbitV1
public import SP03.FlowOrbitV2
public import SP03.FlowOrbitV3

/-! All twenty_seven-seven symmetric free labels from four residue families. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.FlowOrbit.Symmetric
open PrimeLift
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
variable (K : Type) [Field K] [CharP K 1009] [IsAlgClosed K]
theorem realize (u : K) (h : (selector K).IsRoot u) : ∃ X : Mat 4 K, Seed X u := by
  obtain ⟨t,rfl⟩ := IsAlgClosed.exists_pow_nat_eq u (show 0<2 by decide)
  simp only [Polynomial.IsRoot.def,selector,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,one_mul,mul_eq_zero] at h
  rcases h with ((a|a)|a)|a
  · refine ⟨_,Family0.checked t ?_⟩
    norm_num [val]
    convert a using 1
    ring
  · refine ⟨_,Family1.checked t ?_⟩
    norm_num [val]
    convert a using 1
    ring
  · refine ⟨_,Family2.checked t ?_⟩
    norm_num [val]
    convert a using 1
    ring

  · refine ⟨_,Family3.checked t ?_⟩
    norm_num [val]
    convert a using 1
    ring

theorem residue : Supplies K := by
  obtain ⟨f,e,r⟩ := roots_twenty_seven K
  choose X u using fun i => realize K (f i) (r i)
  have a (i) : X i left left + 8 = f i := (u i).2.2.2.2
  refine ⟨X,fun i j t => e ?_,fun i => by rw [a]; exact u i⟩
  change X i left left = X j left left at t
  rw [← a,← a,t]

theorem twenty_seven {d : Ix → ℂ} (v : AlgebraicIndependent ℚ d) : 27 ≤ Census32.V d :=
  count residue v

#print axioms twenty_seven
end SP03.Triple.FourSplit.FlowOrbit.Symmetric

