module

public import TR31.GeometrySeven
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Block variations in a common tangent space

For p = 4 with two blocks and p = 3 with three, expand the derivative of a
wedge of sums in words recording the block of each letter. Balanced words
cancel when taking differences. Every remaining word has at least p−1 entries
in one block, so belongs to that block's tangent space.
-/

@[expose] public section
noncomputable section

namespace TR31
open Module exteriorPower

variable {p N m : ℕ} {K : Type} [Field K]

private def restrictMatrix (v : Fin p → Fin N → K) (I : Rows p N) :
    Matrix (Fin p) (Fin p) K :=
  Matrix.of fun a b => v b (Set.powersetCard.ofFinEmbEquiv.symm I a)

private theorem coord_update (v : Fin p → Fin N → K) (I : Rows p N)
    (l : Fin p) (y : Fin N → K) :
    wedgeCoordinates K p N (ιMulti K p (Function.update v l y)) I =
      (restrictMatrix v I).cramer (fun a => y (Set.powersetCard.ofFinEmbEquiv.symm I a)) l := by
  rw [wedgeCoordinates, Basis.equivFun_apply, basis_repr_apply,
    ιMultiDual_apply_ιMulti, ← Matrix.det_transpose, Matrix.cramer_apply]
  congr 1
  ext i j
  by_cases h : j = l <;> simp [h, Basis.coord_apply, Pi.basisFun_repr, restrictMatrix]

/-- All wedges with at most one factor outside the span of a frame are in its tangent space. -/
theorem mem_wedgeTangent_of_almost (v w : Fin p → Fin N → K) (l : Fin p)
    (hw : ∀ j, j ≠ l → w j ∈ Submodule.span K (Set.range v)) :
    ιMulti K p w ∈ wedgeTangent K v := by
  have h : ∀ j, ∃ a : Fin p → K, j ≠ l → ∑ i, a i • v i = w j := by
    intro j
    by_cases hj : j = l
    · exact ⟨0, fun h' => (h' hj).elim⟩
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hw j hj)
    exact ⟨a, fun _ => ha⟩
  choose a ha using h
  let A := Matrix.of fun i j => a j i
  let u := fun j => ∑ i, a j i • v i
  have hu : Function.update u l (w l) = w := by
    funext j
    by_cases hj : j = l
    · subst j
      rw [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact ha j hj
  have hid : ιMulti K p w = ∑ k, A.adjugate l k • ιMulti K p (Function.update v k (w l)) := by
    apply (wedgeCoordinates K p N).injective
    funext I
    have hm : restrictMatrix u I = restrictMatrix v I * A := by
      ext i j
      simp only [restrictMatrix, Matrix.of_apply, u, A, Matrix.mul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    conv_lhs => rw [← hu]
    rw [coord_update, hm, Matrix.cramer_eq_adjugate_mulVec, Matrix.adjugate_mul_distrib,
      ← Matrix.mulVec_mulVec, ← Matrix.cramer_eq_adjugate_mulVec (restrictMatrix v I)]
    simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, coord_update]
    rfl
  rw [hid]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k,w l),rfl⟩)

/-- Infinitesimal change of a wedge when all p columns vary together. -/
def variation (K : Type) [CommRing K] (v w : Fin p → Fin N → K) : ⋀[K]^p (Fin N → K) :=
  ∑ l, ιMulti K p (Function.update v l (w l))

theorem variation_mem (v w : Fin p → Fin N → K) : variation K v w ∈ wedgeTangent K v :=
  Submodule.sum_mem _ fun l _ => Submodule.subset_span ⟨(l,w l),rfl⟩

private theorem variation_words (u : Fin m → Fin p → Fin N → K) (a : Fin m) :
    variation K (fun j => ∑ i, u i j) (u a) =
      ∑ r : Fin p → Fin m, (∑ j, if r j = a then 1 else 0 : ℕ) •
        ιMulti K p (fun j => u (r j) j) := by
  unfold variation
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin p → Fin m)))]
  refine Finset.sum_congr rfl fun l _ => ?_
  let g : Fin p → Fin m → Fin N → K := fun j i =>
    if j = l then (if i = a then u i j else 0) else u i j
  have he : Function.update (fun j => ∑ i, u i j) l (u a l) = fun j => ∑ i, g j i := by
    funext j
    by_cases hj : j = l <;> simp [g,hj]
  rw [he]
  refine ((ιMulti K p).toMultilinearMap.map_sum (α := fun _ => Fin m) g).trans ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  change ιMulti K p (fun j => g j (r j)) = _
  by_cases hr : r l = a
  · rw [ite_eq_left hr, one_smul]
    congr 1
    funext j
    by_cases hj : j = l <;> simp [g,hj,hr]
  · rw [ite_eq_right hr, zero_smul]
    apply AlternatingMap.map_coord_zero _ l
    simp [g, hr]

def BalancedOrAlmost (p m : ℕ) : Prop :=
  ∀ (r : Fin p → Fin m) (a b : Fin m),
    (∑ j, if r j = a then 1 else 0 : ℕ) = (∑ j, if r j = b then 1 else 0 : ℕ) ∨
    ∃ (i : Fin m) (l : Fin p), ∀ j, j ≠ l → r j = i

theorem block_difference_mem (u v : Fin m → Fin p → Fin N → K) (a b : Fin m)
    (hu : ∀ i j, u i j ∈ Submodule.span K (Set.range (v i))) (hb : BalancedOrAlmost p m) :
    variation K (fun j => ∑ i, u i j) (u a) - variation K (fun j => ∑ i, u i j) (u b) ∈
      ⨆ i, wedgeTangent K (v i) := by
  rw [variation_words, variation_words, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro r _
  rcases hb r a b with h | ⟨i,l,h⟩
  · rw [h, sub_self]
    exact Submodule.zero_mem _
  · have hw : ιMulti K p (fun j => u (r j) j) ∈ wedgeTangent K (v i) :=
      mem_wedgeTangent_of_almost _ _ l (by intro j hj; rw [h j hj]; exact hu i j)
    apply Submodule.mem_iSup_of_mem i
    exact Submodule.sub_mem _ (Submodule.smul_of_tower_mem _ _ hw) (Submodule.smul_of_tower_mem _ _ hw)

theorem balancedOrAlmost42 : BalancedOrAlmost 4 2 := by
  unfold BalancedOrAlmost
  decide

theorem balancedOrAlmost33 : BalancedOrAlmost 3 3 := by
  unfold BalancedOrAlmost
  decide

end TR31

