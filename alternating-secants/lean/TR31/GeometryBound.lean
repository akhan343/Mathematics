module

public import TR31.GeometrySpace

/-!
# The upper dimension bound

Over the fraction field all frames have independent columns. This follows by
specializing the top p by p minor to the identity. We use this observation only
over the generic field. Individual bad specializations need no smoothness
assumption for the upper bound.
-/

@[expose] public section
noncomputable section

namespace TR31
open MvPolynomial Module

variable {p N s : ℕ} {K : Type} [Field K]

private theorem finrank_sup_finset_le {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : Fin s → Submodule K V) (S : Finset (Fin s)) :
    finrank K ↥(S.sup F) ≤ ∑ j ∈ S, finrank K (F j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.sup_insert, Finset.sum_insert hj]
    apply le_trans _ (Nat.add_le_add_left ih _)
    exact (Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq _ _)

theorem tangentMatrix_rank_le_of_independent (x : Param p N s → K) (hp : 0 < p)
    (hx : ∀ j, LinearIndependent K (frame x j)) :
    (tangentMatrix x).rank ≤ expectedDim p N s := by
  apply le_min
  · exact (Matrix.rank_le_card_height _).trans_eq (rows_card p N)
  · rw [tangentMatrix_rank, ← Finset.sup_univ_eq_iSup]
    refine (finrank_sup_finset_le (fun j => wedgeTangent K (frame x j)) Finset.univ).trans ?_
    simp [wedgeTangent_finrank hp (hx _)]

abbrev GenericField (p N s : ℕ) :=
  FractionRing (MvPolynomial (Param p N s) ℂ)

/-- All parameter entries interpreted as elements of the rational function field. -/
def genericParam (p N s : ℕ) : Param p N s → GenericField p N s :=
  algebraMap (MvPolynomial (Param p N s) ℂ) (GenericField p N s) ∘ X

theorem genericParam_independent (hn : p ≤ N) (j : Fin s) :
    LinearIndependent (GenericField p N s) (frame (genericParam p N s) j) := by
  let A : Matrix (Fin p) (Fin p) (MvPolynomial (Param p N s) ℂ) :=
    Matrix.of fun a b => X (j,Fin.castLE hn a,b)
  let a : Param p N s → ℂ := fun t => if t.2.1 = Fin.castLE hn t.2.2 then 1 else 0
  have ha : (eval a).mapMatrix A = 1 := by
    ext i k
    simp [RingHom.mapMatrix_apply, A, a, Matrix.one_apply, (Fin.castLE_injective hn).eq_iff]
  have hd : A.det ≠ 0 := by
    intro h
    have hh := (eval a).map_det A
    rw [ha, Matrix.det_one, h, map_zero] at hh
    exact zero_ne_one hh
  let f := algebraMap (MvPolynomial (Param p N s) ℂ) (GenericField p N s)
  have hf : (f.mapMatrix A).det ≠ 0 := by
    rw [← RingHom.map_det, ne_eq, map_eq_zero_iff f (IsFractionRing.injective _ _)]
    exact hd
  apply LinearIndependent.of_comp (LinearMap.funLeft _ _ (Fin.castLE hn))
  exact Matrix.linearIndependent_cols_of_det_ne_zero hf

theorem genericJacobian_pluckerSum (p N s : ℕ) :
    genericJacobian (pluckerSum p N s) = tangentMatrix (genericParam p N s) := by
  rw [genericJacobian, jacobian_pluckerSum, map_tangentMatrix]
  rfl

theorem genericJacobian_pluckerSum_rank_le (p N s : ℕ) (hp : 0 < p) (hn : p ≤ N) :
    (genericJacobian (pluckerSum p N s)).rank ≤ expectedDim p N s := by
  rw [genericJacobian_pluckerSum]
  exact tangentMatrix_rank_le_of_independent _ hp (genericParam_independent hn)

theorem tangentMatrix_rank_le (x : Param p N s → ℂ) (hp : 0 < p) (hn : p ≤ N) :
    (tangentMatrix x).rank ≤ expectedDim p N s := by
  rw [← jacobianAt_pluckerSum]
  exact (rank_jacobianAt_le _ _).trans (genericJacobian_pluckerSum_rank_le _ _ _ hp hn)

theorem genericJacobian_pluckerSum_one (p N : ℕ) (hp : 0 < p) (hn : p ≤ N) :
    (genericJacobian (pluckerSum p N 1)).rank = p * (N - p) + 1 := by
  rw [genericJacobian_pluckerSum]
  exact tangentMatrix_rank_one _ hp (genericParam_independent hn 0)

end TR31

