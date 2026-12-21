module
public import SP03.MarkedChart

/-! All local counts at rank one coincide, including zero counts. -/
@[expose] public section
noncomputable section
namespace SP03.Series
variable {m : ℕ} {U V : ComplexMat m}

theorem conjugate_lifts (a : AlgebraicIndependent ℚ (flat U))
    (b : AlgebraicIndependent ℚ (flat V)) (z : CentreOne U) (w : CentreOne V) :
    Nonempty (Above U z.val ≃ Above V w.val) := by
  obtain ⟨f,e,h⟩ := marked_conjugate a b z w
  have k := preserves_input (U:=U) (V:=V) f fun i j => congrArg (fun A => A i j) e
  refine ⟨Equiv.subtypeEquiv (extend_coeff f).mapMatrix.toEquiv fun X => ?_⟩
  change (_ ∧ _) ↔ (critical (rescaled V) ((extend_coeff f).mapMatrix X) ∧
    limit ((extend_coeff f).mapMatrix X) = w.val)
  rw [transport (extend_coeff f),k,preserves_limit,← h,f.mapMatrix.injective.eq_iff]

theorem weight_one (a : AlgebraicIndependent ℚ (flat U)) (z : CentreOne U) :
    weight m 1 = 2*m * Nat.card (Above U z.val) := by
  obtain ⟨e,h⟩ := central_one_sum a
  have k (i : Fin (2*m)) : Nat.card (Above U (e i).val) = Nat.card (Above U z.val) :=
    Nat.card_congr (conjugate_lifts a a (e i) z).some
  simp [h,k]

theorem local_uniform (hm : 0 < m) :
    ∃ d : ℕ, weight m 1 = 2*m*d ∧
      ∀ U : ComplexMat m, AlgebraicIndependent ℚ (flat U) → ∀ z : CentreOne U,
        Nonempty (Above U z.val ≃ Fin d) := by
  obtain ⟨U,a,_⟩ := witnesses m
  obtain ⟨e⟩ := central_one_independent a
  let z := e.symm ⟨0,by omega⟩
  let := finite_above a z.val
  exact ⟨_,weight_one a z,fun V b w =>
    ⟨(conjugate_lifts b a w z).some.trans (Finite.equivFin _)⟩⟩

theorem rank_four_local :
    ∃ d : ℕ, (∀ U : ComplexMat 4, AlgebraicIndependent ℚ (flat U) →
      ∀ z : CentreOne U, Nonempty (Above U z.val ≃ Fin d)) ∧
      ∀ n, GenericCount 4 n ↔ n = 16 + 8*d + weight 4 2 + weight 4 3 + weight 4 4 := by
  obtain ⟨d,h,k⟩ := local_uniform (m:=4) (by decide)
  exact ⟨d,k,fun n => by rw [rank_four_by_rank,h]⟩

end SP03.Series
end
