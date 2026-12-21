module
public import SP03.ConeConstants

/-! A deformation through any affine point whose first velocity admits
all derivations in the allowed subspace. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation
open Matrix Gauge.Plane.Pole DiagPhase DiagonalLoss Module
set_option maxHeartbeats 3000000
variable {d : Idx 4 → ℂ} {X : M}

theorem full_velocity (d : Idx 4 → ℂ) (X : M) :
    ∃ E ∈ speeds d X, Varies d X E := by
  let P := speeds d X
  let n := finrank ℂ P
  let B := finBasis ℂ P
  let L (i : Fin n) : M := B i
  let f : I ⊕ (Fin n × Entry 4) → ℂ := Sum.elim d (fun j => flat (L j.1) j.2)
  obtain ⟨w,_,a⟩ := supplies (ι:=Fin n) f
  refine ⟨∑ i, w i • L i, P.sum_mem fun i _ => P.smul_mem _ (B i).property,?_⟩
  intro A h
  let Z : P := ⟨A,h⟩
  obtain ⟨θ,r,k⟩ := a (B.repr Z)
  have s (i : Fin n) (x y : I) : θ (L i x y)=0 := r (.inr (i,x,y))
  have e : ∑ i, B.repr Z i • L i = A := by
    have t := congrArg P.subtype (B.sum_repr Z)
    rw [map_sum] at t
    simp only [map_smul] at t
    exact t
  refine ⟨θ,fun i => r (.inl i),?_⟩
  refine Eq.trans ?_ e
  ext i j
  simp only [md,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,
    Derivation.leibniz,s,k,mul_zero,zero_add,mul_comm]
  rfl

theorem through (c : critical (diagonal d) X) (g : F ≃+* ℂ) :
    ∃ (E : M) (U Y : HF), E ∈ speeds d X ∧ Varies d X E ∧
      critical U Y ∧ AlgebraicIndependent ℚ (flat (g.mapMatrix U)) ∧
      DiagPhase.Jet U (diagonal d) E ∧ over X Y := by
  obtain ⟨E,h,r⟩ := full_velocity d X
  obtain ⟨x,S,⟨s,t⟩,_⟩ := normal_iff.mp c
  obtain ⟨W,Z,L,k,p,q⟩ := actual s x t (available s x t h)
  obtain ⟨U,Y,a,i,v,w⟩ := perturb g 2 k
  have y := w.add q
  have z := v.add p
  rw [sub_add_sub_cancel] at y z
  exact ⟨E,U,Y,h,r,a,i,z,DiagPhase.Jet.now (H:=L) y⟩

#print axioms full_velocity
#print axioms through

end SP03.Series.PoleVariation
end
