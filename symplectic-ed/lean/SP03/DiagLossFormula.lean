module
public import SP03.DiagLossLength

/-! An exact correction formula for any algebraically independent Hahn deformation. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagonalLoss
open Matrix Gauge.Plane.Pole PrimeLift PrimeFiber
variable {m n : ℕ} {D V : ComplexMat m} {U Z : Mat m F}

open Module
variable {g : F ≃+* ℂ}

theorem independent_regular (a : AlgebraicIndependent ℚ (flat (g.mapMatrix U))) :
    Regular U := by
  obtain ⟨φ,r⟩ := embed_data a
  let ψ := g.symm.toRingHom.comp φ
  have u : ψ.mapMatrix (dataOver m) = U := by
    refine Matrix.ext fun i j => ?_
    change g.symm (φ (dataOver m i j)) = U i j
    rw [PrimeFiber.data_entry,r (i,j)]
    exact g.symm_apply_apply _
  exact u ▸ regular_of_unit ψ (generic_det m)

theorem independent_equiv (a : AlgebraicIndependent ℚ (flat (g.mapMatrix U))) :
    Nonempty (Solutions U ≃ Fin (edDegree m)) := by
  obtain ⟨e⟩ := independent_count a
  let b : Solutions U ≃ {Z // critical (g.mapMatrix U) Z} :=
    Equiv.subtypeEquiv g.mapMatrix.toEquiv (Series.transport g _)
  exact ⟨b.trans e⟩

theorem length_add_poles (f : Finite {Y // critical D Y}) (h : over D U)
    (a : AlgebraicIndependent ℚ (flat (g.mapMatrix U))) :
    finrank ℂ (AlgebraAt D) + Nat.card (Esc U) = edDegree m := by
  classical
  obtain ⟨e⟩ := independent_equiv a
  let := Finite.of_equiv _ e.symm
  rw [bounded_length f h (independent_regular a),← Nat.card_sum]
  exact (Nat.card_congr ((Equiv.sumCompl (fun Z : Solutions U => low 0 Z.val)).trans e)).trans
    (Nat.card_fin _)

theorem strict_of_independent (f : Finite {Y // critical D Y}) (h : over D U)
    (a : AlgebraicIndependent ℚ (flat (g.mapMatrix U))) (c : critical U Z) (b : ¬low 0 Z) :
    finrank ℂ (AlgebraAt D) < edDegree m := by
  obtain ⟨e⟩ := independent_equiv a
  let := Finite.of_equiv _ e.symm
  let : Nonempty (Esc U) := ⟨⟨⟨Z,c⟩,b⟩⟩
  exact (Nat.lt_add_of_pos_right (Nat.card_pos (α:=Esc U))).trans_eq (length_add_poles f h a)

end SP03.Series.DiagonalLoss
end
