module
public import SP03.JetExpAdjust
public import SP03.JetLimit
public import SP03.FlowRayRequired

/-! Interpolation by order-increasing derivations with arbitrary Hahn coefficients. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix DiagonalLoss BoundaryRoute Gauge.Plane.Pole
set_option maxHeartbeats 2000000
variable {m : ℕ} {d : Idx m → ℂ} {V : ComplexMat m} {p q a b : ℚ} {U W X Y : Mat m F}

open HahnSeries
theorem single_diff (D : Derivation ℚ ℂ ℂ) (r : ℚ) (c : ℂ) :
    differentiate 0 D (HahnSeries.single r c)=HahnSeries.single r (D c) := by
  ext s
  simp only [coeff_diff,zero_mul,zero_add,coeff_single]
  split <;> simp

/-- Independent entries give a full system of bounded derivations. Each of
them fixes the diagonal and every pure power of the series parameter. -/
theorem direction (h : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (r : low (p+b) W) :
    ∃ D : Derivation ℚ F F, High b D ∧
      md D (datum (diagonal d)) = 0 ∧ md D (mono p V) = W ∧
      ∀ t : ℚ, D (HahnSeries.single t (1:ℂ)) = 0 := by
  classical
  choose E he e using fun k : Entry m =>
    vary h (of fun i j => if k = (i,j) then (1:ℂ) else 0)
  let w (k : Entry m) : F := HahnSeries.single (-p) (1:ℂ) * W k.1 k.2
  let D : Derivation ℚ F F := ∑ k, w k • differentiate 0 (E k)
  have f (x : F) : D x = ∑ k, w k * differentiate 0 (E k) x := by
    change D.toLinearMap x = _
    unfold D
    rw [Derivation.coe_sum_linearMap,LinearMap.sum_apply]
    exact Finset.sum_congr rfl (fun _ _ => rfl)
  refine ⟨D,?_,?_,?_,?_⟩
  · intro q x hx t u
    rw [f,coeff_sum]
    apply Finset.sum_eq_zero
    intro k _
    have z : Lower b (w k) := by
      intro s g
      unfold w
      rw [coeff_single_mul,r _ _ _ (by linarith),mul_zero]
    have j : Lower q (differentiate 0 (E k) x) := by
      intro s g
      rw [coeff_diff,hx _ g,map_zero,mul_zero,add_zero]
    exact z.mul j t (by linarith)
  · ext i j : 1
    change D (C (diagonal d i j))=0
    rw [f]
    apply Finset.sum_eq_zero
    intro k _
    rw [diff_C,show E k (diagonal d i j)=0 by
      by_cases u : i=j <;> simp [u,he],map_zero,mul_zero]
  · ext i j : 1
    change D (HahnSeries.single p (V i j))=W i j
    have t (k : Entry m) : E k (V i j)=if k=(i,j) then 1 else 0 :=
      congrArg (fun A : ComplexMat m => A i j) (e k)
    rw [f,Finset.sum_eq_single (i,j)]
    · rw [single_diff,t,ite_eq_left rfl]
      change (HahnSeries.single (-p) (1:ℂ) * W i j) * HahnSeries.single p (1:ℂ) = _
      rw [mul_comm _ (HahnSeries.single p _),← mul_assoc,single_mul_single,add_neg_cancel,
        one_mul,single_zero_one,one_mul]
    · intro k _ u
      rw [single_diff,t,ite_eq_right u,map_zero,mul_zero]
    · simp
  · intro t
    rw [f]
    apply Finset.sum_eq_zero
    intro k _
    rw [single_diff,Derivation.map_one_eq_zero,map_zero,mul_zero]

#print axioms direction

end SP03.Series.Jet
end
