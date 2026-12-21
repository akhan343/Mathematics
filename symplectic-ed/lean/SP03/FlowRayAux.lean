module
public import SP03.FlowRayExchange
public import SP03.FlowRaySwap
public import SP03.FlowRayReplace

/-! An auxiliary free direction with a field involution on the two simple roots. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss BoundaryRoute Gauge.Plane.Pole
set_option maxHeartbeats 2500000
variable {d : I → ℂ} {V : M}

theorem pair_in {W : M} (d : I → ℂ) (V : M) (h : ∀ i, flat W i ∈ constants d) :
    pairing W V ∈ enlarge d V := by
  simp only [pairing,trace,diag_apply,Matrix.mul_apply,transpose_apply]
  refine sum_mem fun i _ => sum_mem fun j _ => mul_mem ?_ ?_
  · exact constants_le_enlarge d V (h (j,i))
  exact entry_mem_enlarge d V (j,i)

theorem swappable_exists (a : AlgebraicIndependent ℚ d) :
    ∃ W, FreeRay d W ∧ Swappable d W := by
  obtain ⟨V,h⟩ := free_exists d
  have ca (i : CoefficientIndex) : fixedValue d i ∈ constants d :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self _)
  have mA : topCoeff d V false Complex.I 1 ∈ enlarge d V :=
    pair_in (W:=cutA d) d V (fun i => ca (.inr (.inr 0,i)))
  have mB : middle d V false Complex.I 1 ∈ enlarge d V :=
    pair_in (W:=cutB d) d V (fun i => ca (.inr (.inr 1,i)))
  have mC : bottom d V false Complex.I 1 ∈ enlarge d V :=
    pair_in (W:=cutC d) d V (fun i => ca (.inr (.inr 2,i)))
  have c : flat (cutB d) p0 ∈ enlarge d V :=
    constants_le_enlarge d V (ca (.inr (.inr 1,p0)))
  let := enlarge_countable d V
  obtain ⟨z,u,v,t,n,p,q,f,x,y⟩ := moving_swap (enlarge d V)
    mA mB mC c (entry_mem_enlarge d V p0) (top_nonzero a h) (bottom_nonzero a h)
      (cutB_nonzero a)
  let g : ℂ ≃ₐ[constants d] ℂ := AlgEquiv.ofRingEquiv (f:=f.toRingEquiv)
    (fun l => f.commutes ⟨l.val,constants_le_enlarge d V l.property⟩)
  refine ⟨updated V z,replace_free h p0 t,u,v,g,n,?_,?_,?_,y⟩
  · rwa [Quadratic,updated_top a,updated_bottom a,updated_middle]
  · rwa [Quadratic,updated_top a,updated_bottom a,updated_middle]
  ext i j
  change f (Function.update (flat V) p0 z (i,j)) = Function.update (flat V) p0 z (i,j)
  by_cases e : (i,j)=p0
  · rw [e,Function.update_self,x]
  rw [Function.update_of_ne e]
  exact f.commutes ⟨_,entry_mem_enlarge d V (i,j)⟩

#print axioms swappable_exists

end SP03.Series.DiagPhase.FlowPole
end
