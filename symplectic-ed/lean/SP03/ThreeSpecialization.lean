module
public import SP03.ThreeReduction

/-! An exact six-parameter specialization criterion for the original Euclidean distance degree. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}


theorem generic_deformation {D : ComplexMat m} :
    ∃ U : Mat m Series.F, over D U ∧ Nonempty ({Z // critical U Z} ≃ Fin (edDegree m)) := by
  obtain ⟨P,h,a⟩ := line_exists D
  obtain ⟨f⟩ := complex_model
  obtain ⟨e⟩ := independent_count (independent_image f a)
  refine ⟨formal P,h ▸ over_formal P,?_⟩
  let g : {Z // critical (formal P) Z} ≃ {Z // critical (image f P) Z} :=
    Equiv.subtypeEquiv f.mapMatrix.toEquiv (Series.transport f _)
  exact ⟨g.trans e⟩

variable {D : ComplexMat m}
def EdIntegral (D : ComplexMat m) :=
  ∀ {U Z : Mat m Series.F}, critical U Z → over D U → low 0 Z

theorem regular_specialization (b : EdIntegral D)
    (r : ∀ X, critical D X → Function.Injective (linOp D X)) :
    Nonempty ({X // critical D X} ≃ Fin (edDegree m)) := by
  obtain ⟨U,h,⟨e⟩⟩ := generic_deformation (D:=D)
  have v (X : {Z // critical U Z}) : critical D (Series.part 0 X.val) := by
    simpa only [h.2] using reduce_ed X.property h.1 (b X.property h)
  let f : {Z // critical U Z} → {X // critical D X} :=
    fun X => ⟨_,v X⟩
  have i : Function.Injective f := by
    intro X Y t
    apply Subtype.ext
    apply same_residue X.property Y.property h.1 (b X.property h) (b Y.property h)
      (congrArg Subtype.val t)
    rw [h.2]
    exact r _ (v Y)
  by_cases s : Function.Surjective f
  · exact ⟨(Equiv.ofBijective f ⟨i,s⟩).symm.trans e⟩
  unfold Function.Surjective at s
  push Not at s
  obtain ⟨x,w⟩ := s
  let y : Fin (edDegree m+1) → {X // critical D X} := Fin.cons x (f ∘ e.symm)
  have t : Function.Injective y := by
    intro k l
    refine Fin.cases ?_ (fun a => ?_) k <;> refine Fin.cases ?_ (fun d => ?_) l
    · intro; rfl
    · simpa [y] using (fun p => False.elim (w (e.symm d) (Eq.symm p)) :
        x=f (e.symm d) → (0 : Fin (edDegree m+1)) = d.succ)
    · simpa [y] using (fun p => False.elim (w (e.symm a) p) :
        f (e.symm a)=x → a.succ = (0 : Fin (edDegree m+1)))
    · simpa [y] using (fun p => e.symm.injective (i p) : f (e.symm a)=f (e.symm d) → a=d)
  exact False.elim (Nat.not_succ_le_self _ (regular_lower D (fun i => (y i).val)
    (Subtype.val_injective.comp t) (fun i => (y i).property)
      (fun i => regular_of_surj (LinearMap.surjective_of_injective (r _ (y i).property)))))

theorem diagonal_three_criterion {d : Idx 3 → ℂ} (a : AlgebraicIndependent ℚ d)
    (r : ∀ X, critical (diagonal d) X → Function.Injective (linOp (diagonal d) X))
    (n : ℕ) :
    GenericCount 3 n ↔ Nonempty ({X // critical (diagonal d) X} ≃ Fin n) := by
  obtain ⟨e⟩ := regular_specialization (D:=diagonal d) (fun h v => ed_no_escape_three a h v) r
  rw [generic_iff_degree]
  exact ⟨fun h => h ▸ ⟨e⟩,fun ⟨f⟩ => Fin.equiv_iff_eq.mp ⟨e.symm.trans f⟩⟩

end Pole

end SP03.Series.Gauge.Plane
end

