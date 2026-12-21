module
public import SP03.Projection

/-! Bound any list of simple solutions lying on a linear subspace
by two to the power of its dimension. The other zeros of the projected
equations may be singular or form positive-dimensional components. -/
@[expose] public section
noncomputable section
namespace SP03
open Module Matrix MvPolynomial
variable {m n : ℕ} {ι σ τ : Type} [Fintype ι]

def linearCombinationPoly [DecidableEq ι] (P : (ι → ℂ) →ₗ[ℂ] (τ → ℂ))
    (p : ι → MvPolynomial σ ℂ) (j : τ) :=
  ∑ i, C (P (Pi.single i 1) j) * p i

theorem linearCombination_degree [DecidableEq ι] (P : (ι → ℂ) →ₗ[ℂ] (τ → ℂ))
    (p : ι → MvPolynomial σ ℂ) (h : ∀ i, (p i).totalDegree ≤ n) (j : τ) :
    (linearCombinationPoly P p j).totalDegree ≤ n := by
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact h i

theorem linearCombination_eval [DecidableEq ι] (P : (ι → ℂ) →ₗ[ℂ] (τ → ℂ))
    (p : ι → MvPolynomial σ ℂ) (v : σ → ℂ) (j : τ) :
    eval v (linearCombinationPoly P p j) = P (fun i => eval v (p i)) j := by
  let y : ι → ℂ := fun i => eval v (p i)
  have e : ∑ i, y i • (Pi.single i 1 : ι → ℂ) = y := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  change _ = P y j
  conv => rhs; rw [← e]
  simp only [linearCombinationPoly,map_sum,map_mul,eval_C,map_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,y,mul_comm]

theorem projected_quadrics [DecidableEq ι] (u : Coords m)
    (L : (ι → ℂ) →ₗ[ℂ] Coords m) (P : Coords m →ₗ[ℂ] (ι → ℂ)) :
    ∃ p : ι → MvPolynomial ι ℂ, (∀ i, (p i).totalDegree ≤ 2) ∧
    ∀ v i, eval v (p i) = P (fullSystem u (L v)) i := by
  let z := linearCombinationPoly L (X (R:=ℂ))
  let p := polynomialForm (fun i => C (u i)) z
  refine ⟨linearCombinationPoly P p,linearCombination_degree _ _
    (form_degree _ _ (by simp) (linearCombination_degree _ _ (by simp))),?_⟩
  intro v i
  have ez (j) : eval v (z j) = L v j := by simp [z,linearCombination_eval]
  have ep : (fun j => eval v (p j)) = fullSystem u (L v) := by
    funext j
    simp only [p,polynomialForm,fullSystem,residual,matrixOf,Matrix.mul_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.transpose_apply,Matrix.of_apply,Matrix.map_apply,
      map_add,map_sub,map_mul,map_sum,eval_C,ez]
  rw [linearCombination_eval,ep]

def flatLinear (m : ℕ) : ComplexMat m ≃ₗ[ℂ] Coords m where
  toFun := flat
  invFun := matrixOf
  left_inv := matrix_flat
  right_inv := flat_matrix
  map_add' := flat_add
  map_smul' := flat_smul

def coordsJac (u x : Coords m) : End ℂ (Coords m) :=
  (flatLinear m).toLinearMap.comp
    ((linOp (matrixOf u) (matrixOf x)).comp (flatLinear m).symm.toLinearMap)

theorem projected_regular (u : Coords m) (L : (ι → ℂ) →ₗ[ℂ] Coords m)
    (P : Coords m →ₗ[ℂ] (ι → ℂ)) (v : ι → ℂ)
    (h : Function.Injective (P.comp ((coordsJac u (L v)).comp L))) :
    RegularAt (fun y => P (fullSystem u (L y))) v := by
  intro z
  obtain ⟨y,rfl⟩ := LinearMap.surjective_of_injective h z
  have d : HasDerivAt (fun t : ℂ => fullSystem u (L v + t • L y)) (coordsJac u (L v) (L y)) 0 :=
    full_derivative (matrixOf u) (matrixOf (L v)) (matrixOf (L y))
  refine ⟨y,?_⟩
  simp only [map_add,map_smul]
  exact (LinearMap.toContinuousLinearMap P).hasFDerivAt.comp_hasDerivAt 0 d

theorem linear_slice_bound (u : Coords m) (L : (ι → ℂ) →ₗ[ℂ] Coords m)
    (inj : Function.Injective L)
    (x : Fin n → ι → ℂ) (ix : Function.Injective x)
    (eq : ∀ i, fullSystem u (L (x i)) = 0)
    (reg : ∀ i, Function.Injective (coordsJac u (L (x i)))) :
    n ≤ 2 ^ Fintype.card ι := by
  classical
  obtain ⟨P,hP⟩ := common_projection
    (fun i => (coordsJac u (L (x i))).comp L) (fun i => (reg i).comp inj)
  let g := fun y => P (fullSystem u (L y))
  have smooth : ContDiff ℂ 1 g :=
    (LinearMap.toContinuousLinearMap P).contDiff.comp ((smooth_fixed u).comp
      (LinearMap.toContinuousLinearMap L).contDiff)
  have zero (i) : g (x i) = 0 := by simp only [g,eq,map_zero]
  have all := persist_many smooth x ix zero (fun i => projected_regular u L P _ (hP i))
  obtain ⟨p,deg,ep⟩ := projected_quadrics u L P
  obtain ⟨S,fin,b⟩ := generic_perturbation_bound p deg n
  obtain ⟨t,ht,ok⟩ := (infinite_of_mem_nhds (0 : ℂ) all).exists_notMem_finite fin
  have e : perturbed p t = deform g t := by
    funext v i
    simp [deform,perturbed,ep,g]
  exact b t ok (e.symm ▸ (show Many (deform g t) n from ht))

theorem subspace_bound {u : Coords m} (a : AlgebraicIndependent ℚ u)
    (S : Submodule ℂ (ComplexMat m)) (mem : ∀ X, critical (matrixOf u) X → X ∈ S) :
    edDegree m ≤ 2 ^ finrank ℂ S := by
  let d := finrank ℂ S
  let e := LinearEquiv.ofFinrankEq (R:=ℂ) (Fin d → ℂ) S (by
    rw [finrank_fintype_fun_eq_card,Fintype.card_fin])
  let L := (flatLinear m).toLinearMap.comp (S.subtype.comp e.toLinearMap)
  have inj : Function.Injective L := (flatLinear m).injective.comp
    (Subtype.val_injective.comp e.injective)
  obtain ⟨p⟩ := independent_count a
  let y i := (p.symm i).val
  have c (i) : critical (matrixOf u) (y i) := (p.symm i).property
  let x i := e.symm ⟨y i,mem _ (c i)⟩
  have z (i) : L (x i) = flat (y i) := by
    change flat (e (e.symm _)).val = _
    rw [e.apply_symm_apply]
  have ix : Function.Injective x := by
    intro i j eq
    apply p.symm.injective
    exact Subtype.ext ((flatLinear m).injective (by
      change flat (y i) = flat (y j)
      rw [← z,← z,eq]))
  have root (i) : fullSystem u (L (x i)) = 0 := by
    rw [z,full_zero]
    exact c i
  have reg (i) : Function.Injective (coordsJac u (L (x i))) := by
    rw [z]
    exact (flatLinear m).injective.comp
      ((free_bijective (independent_free a) (c i)).1.comp (flatLinear m).symm.injective)
  simpa [d] using linear_slice_bound u L inj x ix root reg

end SP03
end
