module
public import SP03.FlowPoleOrbit
public import SP03.BoundaryRouteLines

/-! The 16 moving candidates are pairwise distinct already under the
velocity hypotheses of the through-point construction. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss AlgBridge BoundaryRoute Function
set_option maxHeartbeats 2400000
variable {U : HF} {d : I → ℂ} {V : M}

def Clear (d : I → ℂ) (V : M) :=
  ∀ p : Conic, pairing (infinity d p) V ≠ 0 ∧ test d p V ≠ 0

theorem candidate_distinct (a : AlgebraicIndependent ℚ d) (h : Clear d V) :
    Injective (fun w : Choices => AlgBridge.line (BoundaryRoute.candidate d V w)) := by
  rintro ⟨b,e,t,i⟩ ⟨b',e',t',i'⟩ r
  obtain ⟨c,k⟩ := Submodule.span_singleton_eq_span_singleton.mp r.symm
  obtain ⟨u,v,x,y,_⟩ := projective_injective a (sq_phase e) (sq_sign t) (sq_phase e')
    (sq_sign t') (b:=b) (b':=b') (c:=(c : ℂ)) (u:=solution d V b (phaseBit e) (signBit t) i)
    (v:=solution d V b' (phaseBit e') (signBit t') i') k.symm
  obtain rfl := u
  obtain rfl := phaseBit_inj v
  obtain rfl := signBit_inj x
  have z : Injective (solution d V b (phaseBit e) (signBit t)) :=
    root_inj (h (b,e,t)).1 (h (b,e,t)).2
  obtain rfl := z y
  rfl

theorem candidate_nonzero (a : AlgebraicIndependent ℚ d) (V : M) (w : Choices) :
    BoundaryRoute.candidate d V w ≠ 0 :=
  (projective_direction a (sq_phase w.2.1) (sq_sign w.2.2.1) w.1 _).1.nz

theorem candidate_zero (h : Clear d V) (w : Choices) :
    pairing (BoundaryRoute.candidate d V w) V=0 := by
  obtain ⟨b,e,t,i⟩ := w
  have z : topCoeff d V b (phaseBit e) (signBit t) ≠ 0 := (h (b,e,t)).1
  rw [BoundaryRoute.candidate,chart_form]
  exact (root_iff z _).mpr ⟨i,rfl⟩

theorem moving_of_hits (a : AlgebraicIndependent ℚ d) (h : Clear d V)
    (v : ∀ w : Choices, Hit U (-1) (BoundaryRoute.candidate d V w)) : Moving U := by
  let e := (Finite.equivFinOfCardEq (α:=Choices) (show Nat.card Choices=16 by simp [Choices])).symm
  choose X c l z k using fun i => (v (e i)).represent (candidate_nonzero a V _)
  refine ⟨X,c,l,z,fun i j q => e.injective (candidate_distinct a h ?_)⟩
  exact (k i).symm.trans (q.trans (k j))

end SP03.Series.DiagPhase.FlowPole
end
