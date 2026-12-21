module
public import SP03.MaximalExistence

/-! If two lifts have the same limit then their first difference must
pair nontrivially with the limiting normal. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix HahnSeries
variable {m : ℕ} {U Z : ComplexMat m} {X Y : Mat m F} {q : ℚ}

theorem derivative_coordinate (c : critical (rescaled U) X) (i j : Idx m)
    (d : Derivation ℚ ℂ ℂ) (v : ∀ k l, d (U k l) = Matrix.single i j (1:ℂ) k l) :
    differentiate 0 d (value (datum U) (scale X)) = -(2 * (scale X-datum U) i j) := by
  apply data_derivative _ i j _ _ (stationary nonzero (U:=datum U) c)
  · obtain ⟨H,h,e⟩ := scaled_tangent c.1 parameter 0 (differentiate 0 d)
      (by rw [diff_parameter,map_zero])
    rw [show (0:F) • (parameter • X) = 0 by ext i j : 1; exact zero_mul _,zero_add] at e
    exact ⟨H,h,e⟩
  · ext k l : 1
    change differentiate 0 d (C (U k l)) = Matrix.single i j (1:F) k l
    rw [diff_C,v,Matrix.single_apply,Matrix.single_apply]
    split <;> simp

theorem detects_difference (a : AlgebraicIndependent ℚ (flat U))
    (c : critical (rescaled U) X) (b : critical (rescaled U) Y)
    (h : (value (datum U) (scale X) - value (datum U) (scale Y)).coeff q = 0) :
    part q (scale X - scale Y) = 0 := by
  ext i j
  obtain ⟨d,g⟩ := independent_free a (flat (Matrix.single i j 1))
  have v (k l) : d (U k l) = Matrix.single i j (1:ℂ) k l := g (k,l)
  have t := coeff_diff 0 d (value (datum U) (scale X)-value (datum U) (scale Y)) q
  rw [h,map_zero,mul_zero,add_zero,map_sub,derivative_coordinate c i j d v,
    derivative_coordinate b i j d v] at t
  simp only [two_mul,coeff_sub,coeff_neg,coeff_add,Matrix.sub_apply] at t
  change ((scale X - scale Y) i j).coeff q = 0
  rw [Matrix.sub_apply,coeff_sub]
  apply add_self_eq_zero.mp
  linear_combination -t

theorem trace_part (X : Mat m F) (q : ℚ) :
    X.trace.coeff q = (part q X).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,HahnSeries.coeff_sum,part,Matrix.of_apply]

theorem price (x : over Z (X)) (y : over Z (Y))
    (d : low q (X-Y)) (p : pairing (U-Z) (part q (X-Y)) = 0) :
    (value (datum U) (X)-value (datum U) (Y)).coeff q = 0 := by
  let A := X - datum U
  let B := Y - datum U
  let D := X - Y
  have t : A-B = D := by unfold A B D; abel
  have f : Aᵀ*A - Bᵀ*B = Aᵀ*D + Dᵀ*B := by
    clear_value A B D
    rw [← t,transpose_sub,Matrix.mul_sub,Matrix.sub_mul]
    abel
  have l : over (Z-U) A := ⟨x.1.sub (datum_low _),by rw [show A = _ from rfl,part_sub,x.2,part_data]⟩
  have r : over (Z-U) B := ⟨y.1.sub (datum_low _),by rw [show B = _ from rfl,part_sub,y.2,part_data]⟩
  change ((Aᵀ*A).trace - (Bᵀ*B).trace).coeff q = 0
  rw [← trace_sub,f,trace_part,part_add,left_part l.1.tr d,right_part d.tr r.1,
    part_transpose,part_transpose,l.2,r.2,trace_add,← trace_transpose ((part q D)ᵀ * (Z-U)),
    transpose_mul,transpose_transpose]
  have g : ((Z-U)ᵀ * part q D).trace = 0 := by
    rw [← neg_sub,transpose_neg,neg_mul,trace_neg,show ((U-Z)ᵀ * part q D).trace = _ from p,neg_zero]
  rw [g,add_zero]

theorem first_difference (a : AlgebraicIndependent ℚ (flat U)) (x y : Above U Z) (n : x ≠ y) :
    ∃ q : ℚ, 0 < q ∧ low q (scale x.val-scale y.val) ∧
      pairing (U-Z) (part q (scale x.val-scale y.val)) ≠ 0 := by
  have h : over Z (scale x.val) := ⟨integral_scale a x.property.1,x.property.2⟩
  have k : over Z (scale y.val) := ⟨integral_scale a y.property.1,y.property.2⟩
  obtain ⟨q,d,t⟩ := leading (show scale x.val - scale y.val ≠ 0 from fun b =>
    n (Subtype.ext (smul_right_injective _ nonzero (sub_eq_zero.mp b))))
  have pos : 0 < q := lt_of_not_ge fun l => t (by rw [part_sub,h.agree k l,sub_self])
  exact ⟨q,pos,d,fun z => t (detects_difference a x.property.1 y.property.1 (price h k d z))⟩

end SP03.Series
end
