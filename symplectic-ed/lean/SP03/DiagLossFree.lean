module
public import SP03.DiagLossCriterion

/-! Independent leading perturbations force independence of the complete moving data. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagonalLoss
open Matrix Gauge.Plane.Pole PrimeLift PrimeFiber
variable {m n : ℕ} {D V : ComplexMat m} {U Z : Mat m F}

open HahnSeries BoundaryRoute

theorem free_lift (g : F ≃+* ℂ)
    (v : ∀ T : ComplexMat m, ∃ D : Derivation ℚ F F, low 0 (md D U) ∧ part 0 (md D U)=T) :
    AlgebraicIndependent ℚ (flat (g.mapMatrix U)) := by
  classical
  let I := (1 : Matrix (Entry m) (Entry m) ℂ)
  choose D h r using fun j : Entry m => v (matrixOf (fun i => I i j))
  choose A a b using fun j => integral_represent (h j)
  let L : Matrix (Entry m) (Entry m) integral := of fun i j => A j i.1 i.2
  have l : reduction.mapMatrix L=1 := by
    refine Matrix.ext fun i j => ?_
    exact congrArg (fun Z : ComplexMat m => Z i.1 i.2) ((b j).trans (r j))
  have n : L.det ≠ 0 := by
    intro e
    have t := RingHom.map_det reduction L
    rw [l,det_one,e,map_zero] at t
    exact zero_ne_one t
  let M := integral.subtype.mapMatrix L
  have k : IsUnit M.det := by
    rw [isUnit_iff_ne_zero,← RingHom.map_det]
    exact (map_ne_zero_iff _ integral.subtype_injective).mpr n
  apply free_independent
  intro w
  let y := g.symm ∘ w
  let x := M⁻¹ *ᵥ y
  let δ : Derivation ℚ F F := ∑ j, x j • D j
  refine ⟨push g δ,fun i => ?_⟩
  change g (δ (g.symm (g (U i.1 i.2)))) = w i
  rw [g.symm_apply_apply]
  apply g.symm.injective
  rw [g.symm_apply_apply]
  have e : M *ᵥ x = y := by rw [show x = M⁻¹ *ᵥ y from rfl,mulVec_mulVec,mul_nonsing_inv _ k,one_mulVec]
  change δ.toLinearMap (U i.1 i.2) = y i
  unfold δ
  rw [← e,Derivation.coe_sum_linearMap,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change x j * D j (U i.1 i.2) = M i j * x j
  rw [mul_comm]
  exact congrArg (fun z => z * x j) (congrArg (fun Z : Mat m F => Z i.1 i.2) (a j)).symm

variable {d : Idx m → ℂ} {Y : Mat m F} {p : ℚ}

theorem independent_input (g : F ≃+* ℂ) (j : low p Y)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y)))) :
    AlgebraicIndependent ℚ (flat (g.mapMatrix (BoundaryRoute.input d Y))) := by
  apply free_lift
  intro T
  obtain ⟨δ,r,b⟩ := vary h T
  let E := differentiate 0 δ
  have t : md E (BoundaryRoute.input d Y)=md E Y := by
    rw [differentiate_input]
    have z : md δ (diagonal d)=0 := by
      ext i k; by_cases h : i=k <;> simp [md,h,r]
    rw [z,show datum (0 : ComplexMat m)=0 by ext i k : 1; simp [datum],zero_add]
  let D : Derivation ℚ F F := (single (-p) (1:ℂ)) • E
  have y (i k) (q : ℚ) :
      (md D (BoundaryRoute.input d Y) i k).coeff q = (md E Y i k).coeff (q+p) := by
    change (single (-p) (1:ℂ) * md E (BoundaryRoute.input d Y) i k).coeff q = _
    rw [t,coeff_single_mul,sub_neg_eq_add,one_mul]
  refine ⟨D,fun i k q l => ?_,?_⟩
  · rw [y]
    exact low_diff 0 δ j i k _ (by linarith)
  rw [← b,← Ray.first_diff]
  exact Matrix.ext fun i k => (y i k 0).trans (by rw [zero_add]; rfl)

end SP03.Series.DiagonalLoss
end
