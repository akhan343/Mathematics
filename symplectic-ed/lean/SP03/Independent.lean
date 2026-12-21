module
public import SP03.CriticalValue
public import Mathlib.FieldTheory.Separable

/-! At every datum algebraically independent over ℚ, the generic
eliminant gives all the critical values with no multiplicities.
The conclusion makes no assertion for a fixed rational datum. -/
@[expose] public section
noncomputable section
namespace SP03
open Module
variable {m : ℕ}

theorem independent_free {σ : Type} {u : σ → ℂ} (a : AlgebraicIndependent ℚ u) :
    freeData u := by
  classical
  obtain ⟨s,sub,b⟩ := exists_isTranscendenceBasis_superset (A:=ℂ)
    (s:=Set.range u) (R:=ℚ) a.to_subtype_range
  let g := fun i => (⟨u i,sub ⟨i,rfl⟩⟩ : s)
  have inj : Function.Injective g := fun _ _ e => a.injective (congrArg Subtype.val e)
  intro w
  obtain ⟨D,hD⟩ := deriv_basis b (Function.extend g w 0)
  exact ⟨D,fun i => (hD (g i)).trans (inj.extend_apply _ _ _)⟩

theorem free_finite {u : Coords m} (f : freeData u) :
    ∃ n : ℕ, Nonempty ({x // fullSystem u x = 0} ≃ Fin n) := by
  classical
  let P (n : ℕ) := Many (fullSystem u) n
  have z : P 0 := ⟨Fin.elim0,Function.injective_of_subsingleton _,fun i => i.elim0⟩
  let n := Nat.findGreatest P (2^(4*m*m))
  have exists_n : P n := Nat.findGreatest_spec (Nat.zero_le _) z
  refine ⟨n,count_of_two_thresholds exists_n fun k => ?_⟩
  exact Nat.not_succ_le_self n (Nat.le_findGreatest (free_bound f k) k)

theorem independent_count {u : Coords m} (a : AlgebraicIndependent ℚ u) :
    Nonempty ({X // critical (matrixOf u) X} ≃ Fin (edDegree m)) := by
  have fr := independent_free a
  obtain ⟨n,⟨e⟩⟩ := free_finite fr
  have h : polys (fixedQuadrics u) = fullSystem u := funext fun x => funext (eval_fixed u x)
  obtain ⟨q⟩ := product_algebra (n:=n) (fixedQuadrics u)
    (by rw [h]; exact free_regular fr) (by rwa [h])
  have size : edDegree m = n := by
    rw [← function_field_degree,independent_dimension a]
    simpa only [finrank_fintype_fun_eq_card,Fintype.card_fin] using q.toLinearEquiv.finrank_eq
  rw [size]
  exact ⟨(fullEquiv u).symm.trans e⟩

theorem independent_values {u : Coords m} (a : AlgebraicIndependent ℚ u)
    (φ : DataField m →+* ℂ) (g : ∀ i, φ (dataVar m i) = u i) :
    ((distanceEliminant m).map φ).Separable ∧
    ∀ z : ℂ, ((distanceEliminant m).map φ).IsRoot z ↔
      ∃! X, critical (matrixOf u) X ∧ value (matrixOf u) X = z := by
  classical
  let P := (distanceEliminant m).map φ
  have ne : P ≠ 0 := Polynomial.map_ne_zero (eliminant_ne m)
  have size : P.natDegree = edDegree m :=
    (Polynomial.natDegree_map φ).trans (eliminant_degree m)
  obtain ⟨b⟩ := independent_count a
  let A := fun i => (b.symm i).val
  let v := fun i => value (matrixOf u) (A i)
  have c (i) : critical (matrixOf u) (A i) := (b.symm i).property
  have f := independent_free a
  have inj : Function.Injective v := fun i j e =>
    b.symm.injective (Subtype.ext (value_injective (U:=matrixOf u) f (c i) (c j) e))
  have root {X} (h : critical (matrixOf u) X) : P.IsRoot (value (matrixOf u) X) :=
    value_root (U:=matrixOf u) φ g h (eliminant_identity m)
  have sub : Finset.univ.image v ⊆ P.roots.toFinset := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ne).mpr (root (c i)))
  have card : (Finset.univ.image v).card = P.roots.card := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,size]
  have eq := Finset.eq_of_subset_of_card_le sub
    ((Multiset.toFinset_card_le _).trans card.ge)
  have nd : P.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (eq ▸ card)
  refine ⟨(Polynomial.nodup_roots_iff_of_splits ne (IsAlgClosed.splits _)).mp nd,fun z => ?_⟩
  constructor
  · intro hz
    have mem : z ∈ P.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ne).mpr hz)
    rw [← eq] at mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    exact ⟨A i,⟨c i,rfl⟩,fun Y hy =>
      value_injective (U:=matrixOf u) f hy.1 (c i) hy.2⟩
  · rintro ⟨X,⟨h,rfl⟩,_⟩
    exact root h

theorem eliminant_separable (m : ℕ) : (distanceEliminant m).Separable := by
  obtain ⟨u,a,_⟩ := independent_on_open (generic_good m)
  obtain ⟨φ,g⟩ := embed_data a
  exact (Polynomial.separable_map φ).mp (independent_values a φ g).1

end SP03
end
