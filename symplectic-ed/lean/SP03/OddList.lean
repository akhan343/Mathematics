module
public import SP03.OddBlock

/-! All products of a rank-one and a rank-three regular point, on the isolated pair. -/
@[expose] public section
noncomputable section
namespace SP03.Odd
open Matrix PrimeFiber PrimeLift Module


open Series.Gauge.Plane.Pole Matching Triple.Census
namespace Split
variable {U : ComplexMat 4}

theorem regular {X : ComplexMat 4} (k : critical U X) (p : Function.Injective (linOp U X)) :
    Simple U X := by
  refine ⟨Triple.Asym.zero_iff.mp k,?_⟩
  rw [jac_det]
  exact (nonsingular_iff U X).mp p

def Found (V : ComplexMat 4) :=
  ∃ X : Fin 2176 → ComplexMat 4, Function.Injective X ∧
    ∀ i, Simple V (X i) ∧ aligned (X i)

theorem initial {d : Idx 4 → ℂ} (a : AlgebraicIndependent ℚ d) : Found (diagonal d) := by
  have u := a.comp _ (both perm).injective
  obtain ⟨X,x,z⟩ := tiles_one _ (u.comp (left 1 3) ((mergeIdx 1 3).injective.comp Sum.inl_injective))
  obtain ⟨Y,y,g⟩ := Triple.Packets.three _ (u.comp (Matching.right 1 3)
    ((mergeIdx 1 3).injective.comp Sum.inr_injective))
  let E := (finProdFinEquiv (m:=4) (n:=544)).symm
  refine ⟨fun l => glue (X (E l).1) (Y (E l).2),?_,?_⟩
  · intro l i h
    obtain ⟨v,q⟩ := block_inj.mp ((place perm).injective h)
    exact E.injective (Prod.ext (x v) (y q))
  intro i
  obtain ⟨c,o,_⟩ := z (E i).1
  have b : Good d (glue (X (E i).1) (Y (E i).2)) := place_good (join u c (g (E i).2) o)
  exact ⟨regular b.1 b.2,(glueXY _ _).2.2⟩

end Split

end SP03.Odd
