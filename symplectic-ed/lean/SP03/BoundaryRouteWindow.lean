module
public import SP03.BoundaryRouteSelection

/-! The linear equations and diagonal entries of the whole initial coefficient window. -/
@[expose] public section
noncomputable section
namespace SP03.Series.BoundaryRoute
open Matrix Gauge.Plane.Pole AlgBridge


variable {m : ℕ} {p q r : ℚ} {X Y Z : Mat m F} {d : Idx m → ℂ}

theorem datum_left (r : ℚ) (A : ComplexMat m) (B : Mat m F) :
    part r (datum A * B) = A * part r B := by
  ext i j
  simp [part,datum,Matrix.mul_apply,HahnSeries.coeff_sum,HahnSeries.C]

theorem datum_right (r : ℚ) (A : ComplexMat m) (B : Mat m F) :
    part r (B * datum A) = part r B * A := by
  ext i j
  simp [part,datum,Matrix.mul_apply,HahnSeries.coeff_sum,HahnSeries.C,HahnSeries.coeff_mul_single]

theorem below_orth {D : ComplexMat m}
    (c : critical (datum D + Y) X) (j : low p Y) (l : low q X)
    (k : r<q+p) : Orth D (part r X) := by
  have h := congrArg (part r) (orth (balance_critical c))
  have w : (datum D)ᵀ=datum Dᵀ := rfl
  rw [std_const,datum_right,datum_left,part_transpose,transpose_add,w,
    Matrix.add_mul,Matrix.mul_add,part_sub,part_add,part_add,datum_left,datum_right,
    low_iff.mp (j.tr.mul l) _ (by rwa [add_comm]),low_iff.mp (l.tr.mul j) _ k,
    add_zero,add_zero,part_transpose] at h
  exact h

theorem before_pair (l : low q X) (j : low p Y) (k : r<q+p) :
    (pairing X Y).coeff r=0 := by
  have w : (pairing X Y).coeff r=(part r (Xᵀ*Y)).trace := by
    simp only [pairing,trace,diag_apply,HahnSeries.coeff_sum]; rfl
  rw [w,low_iff.mp (l.tr.mul j) _ k,trace_zero]

theorem datum_pair (r : ℚ) (X : Mat m F) (A : ComplexMat m) :
    (pairing X (datum A)).coeff r=pairing (part r X) A := by
  rw [pairing,pairing,← part_transpose,← datum_right]
  simp only [trace,diag_apply,HahnSeries.coeff_sum]; rfl

theorem differentiate_input (a : ℂ) (δ : Derivation ℚ ℂ ℂ) :
    md (differentiate a δ) (input d Y)=
      datum (md δ (diagonal d)) + md (differentiate a δ) Y := by
  ext i k : 1
  change differentiate a δ (HahnSeries.C (diagonal d i k) + Y i k)=_
  rw [map_add,diff_C]; rfl

theorem reciprocal (c : critical (input d Y) X) (δ : Derivation ℚ ℂ ℂ) (r : ℚ) :
    (r:ℂ)*pairing (part r X) (md δ (diagonal d)) +
      (pairing (md (differentiate 1 0) X) (md (differentiate 0 δ) Y)).coeff r =
      (pairing (md (differentiate 1 0) Y) (md (differentiate 0 δ) X)).coeff r := by
  obtain ⟨f⟩ := complex_model
  have w := congrArg (fun x : F => x.coeff r)
    (critical_symmetry ((transport f _ _).mp c) (differentiate 1 0) (differentiate 0 δ))
  have a : datum (md (0 : Derivation ℚ ℂ ℂ) (diagonal d))=0 := by
    ext i j : 1; simp [datum,md]
  have t (P Q R : Mat m F) : pairing P (Q+R)=pairing P Q + pairing P R := by
    rw [pairing,pairing,pairing,Matrix.mul_add,trace_add]
  rw [differentiate_input,differentiate_input,a,zero_add,t,HahnSeries.coeff_add,datum_pair,
    euler_part] at w
  simpa only [pairing,transpose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul] using w

theorem diagonal_derivative (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y))))
    (i : Idx m) : ∃ δ : Derivation ℚ ℂ ℂ,
    md δ (diagonal d)=Matrix.single i i 1 ∧ md δ (part p Y)=0 := by
  obtain ⟨δ,r⟩ := independent_free h (Sum.elim (fun k => if k=i then 1 else 0) (fun _ => 0))
  refine ⟨δ,?_,Matrix.ext fun k l => r (.inr (k,l))⟩
  have t (k) : δ (d k)=if k=i then 1 else 0 := r (.inl k)
  ext k l
  by_cases e : k=l
  · subst l; simp [md,t,Matrix.single_apply,eq_comm]
  simp [md,diagonal_apply_ne _ e,Matrix.single_apply]
  grind

theorem below_diagonal (c : critical (input d Y) X) (j : low p Y) (l : low q X)
    (h : AlgebraicIndependent ℚ d) (k : r<q+p) (z : r≠0)
    (i : Idx m) : part r X i i=0 := by
  obtain ⟨δ,u⟩ := independent_free h (fun w => if w=i then 1 else 0)
  have t : md δ (diagonal d)=Matrix.single i i 1 := by
    ext a b
    by_cases e : a=b
    · subst b; simp [md,u,Matrix.single_apply,eq_comm]
    simp [md,diagonal_apply_ne _ e,Matrix.single_apply]
    grind
  have w := reciprocal c δ r
  rw [before_pair (low_diff _ _ l) (low_diff _ _ j) k,
    before_pair (low_diff _ _ j) (low_diff _ _ l) (by rwa [add_comm]),add_zero,t,
    pairing,trace_mul_comm,trace_single_mul,one_smul,transpose_apply] at w
  exact (mul_eq_zero.mp w).resolve_left (by exact_mod_cast z)

theorem window (c : critical (input d Y) X) (j : low p Y) (l : low q X)
    (h : AlgebraicIndependent ℚ d) (k : r<q+p) (z : r≠0) :
    Orth (diagonal d) (part r X) ∧ Orth (diagonal d) (part r X)ᵀ ∧
    (∀ i, part r X i i=0) ∧ (∀ i, part r X i i.swap=0) ∧
    (part r X=0 ∨ 2 ≤ (part r X).rank) := by
  have a := below_orth c j l k
  have v : critical (datum (diagonal d) + Yᵀ) Xᵀ := by
    have t := transpose_branch c
    rwa [input,transpose_add,show (datum (diagonal d))ᵀ=datum (diagonal d) from
      congrArg datum (diagonal_transpose d)] at t
  have b : Orth (diagonal d) (part r X)ᵀ := below_orth v j.tr l.tr k
  have g := below_diagonal c j l h k z
  exact ⟨a,b,g,zero_mate h a b,or_iff_not_imp_left.mpr (two_rows h a b g)⟩

theorem edge_diagonal (c : critical (input d Y) X) (j : low p Y) (l : low q X)
    (δ : Derivation ℚ ℂ ℂ) {i : Idx m} (t : md δ (diagonal d)=Matrix.single i i 1)
    (v : md δ (part p Y)=0) :
    ((q+p:ℚ):ℂ) * part (q+p) X i i = (p:ℂ) * pairing (part p Y) (md δ (part q X)) := by
  have w := reciprocal c δ (q+p)
  have a := Ray.first_pair (low_diff 1 0 j) (low_diff 0 δ l)
  rw [add_comm p q] at a
  rw [Ray.first_pair (low_diff _ _ l) (low_diff _ _ j),a,Ray.first_diff,v,
    show ∀ P : ComplexMat m, pairing P 0=0 by intro P; rw [pairing,Matrix.mul_zero,trace_zero],
    add_zero,t,pairing,trace_mul_comm,trace_single_mul,one_smul,
    transpose_apply,euler_part,Ray.first_diff] at w
  simpa only [pairing,transpose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul] using w

end SP03.Series.BoundaryRoute
end
