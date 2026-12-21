module
public import SP03.FlowRayBracket

/-! For an eigenvector pole the first coefficient affected by the perturbation cannot vanish. -/
@[expose] public section
noncomputable section
namespace SP03.Series.BoundaryRoute
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 450000
variable {m : ℕ} {d : Idx m → ℂ} {V W : ComplexMat m}

theorem double_balance {e : ℂ} (n : e*e= -1) (s : std m ℂ * W=e • W)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (t : Orth (diagonal d) Wᵀ) (u : Orth Vᵀ Wᵀ) : W=0 := by
  let D := diagonal d
  let A := W * D
  let B := D.adjugate * Vᵀ
  have a : A * std m ℂ = -(e • A) := by
    apply orbit_eigen n (by rw [show A=W*D from rfl,← Matrix.mul_assoc,s,Matrix.smul_mul])
    unfold A D
    rw [transpose_mul,diagonal_transpose]
    rwa [Orth,transpose_transpose,diagonal_transpose] at t
  have b : W*Vᵀ * std m ℂ = -(e • (W*Vᵀ)) := by
    apply orbit_eigen n (by rw [← Matrix.mul_assoc,s,Matrix.smul_mul])
    rw [transpose_mul,transpose_transpose]
    rwa [Orth,transpose_transpose,transpose_transpose] at u
  have e₀ : A * B = D.det • (W*Vᵀ) := by
    unfold A B
    rw [Matrix.mul_assoc,← Matrix.mul_assoc D,mul_adjugate,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_smul]
  have v : A * bracket d V = 0 := by
    change A * (B * std m ℂ - std m ℂ * B) = 0
    rw [Matrix.mul_sub,← Matrix.mul_assoc A B,← Matrix.mul_assoc A (std m ℂ),a,Matrix.neg_mul,
      Matrix.smul_mul,e₀,Matrix.smul_mul,b,smul_neg,smul_comm D.det e,sub_self]
  have z : A=0 := by
    apply ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (bracket_ne h))).mul_right_cancel
    rwa [Matrix.zero_mul]
  have j := (Gauge.Plane.distinct_data (show AlgebraicIndependent ℚ d from h.comp Sum.inl Sum.inl_injective)).1
  ext i k
  have l := congrArg (fun X => X i k) z
  rw [show A = W * diagonal d from rfl,Matrix.mul_diagonal] at l
  exact (mul_eq_zero.mp l).resolve_right (j k)

variable {p q : ℚ} {X Y : Mat m F}

theorem orth_edge (c : Orth (input d Y) X) (j : low p Y) (l : low q X)
    (z : Orth (diagonal d) (part (q+p) X)) : Orth (part p Y) (part q X) := by
  have h := congrArg (part (q+p)) c
  have w : (datum (diagonal d))ᵀ=datum (diagonal d) := congrArg datum (diagonal_transpose d)
  have g : part (q+p) (Yᵀ*X)=(part p Yᵀ) * (part q X) := by
    rw [add_comm,part_mul j.tr l]
  rw [input,std_const,datum_right,datum_left,part_transpose,transpose_add,w,
    Matrix.add_mul,Matrix.mul_add,part_sub,part_add,part_add,datum_left,datum_right,
    part_mul l.tr j,g,
    part_transpose,part_transpose,part_transpose] at h
  rw [Orth,Balance,diagonal_transpose] at z
  rw [Orth,Balance]
  simp only [transpose_add,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add]
    at h z ⊢
  linear_combination (norm:=abel) h-z

/-- The coefficient at the upper endpoint of the orthogonality interval
cannot obey the same transverse linear conditions as the earlier terms. -/
theorem forced_edge (c : critical (input d Y) X) (j : low p Y) (v : 0<p) (l : low q X)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y))))
    (w : part q X ≠ 0) {e : ℂ} (n : e*e= -1) (s : std m ℂ * part q X=e • part q X) :
    ¬ Orth (diagonal d) (part (q+p) X)ᵀ := by
  have r : critical (input d Yᵀ) Xᵀ := by
    have t := transpose_branch c
    rwa [input,transpose_add,show (datum (diagonal d))ᵀ=datum (diagonal d) from
      congrArg datum (diagonal_transpose d)] at t
  intro f
  exact w (double_balance n s h (below_orth r j.tr l.tr (by linarith : q<q+p))
    (orth_edge (orth (balance_critical r)) j.tr l.tr f))

theorem edge_ne (c : critical (input d Y) X) (j : low p Y) (v : 0<p) (l : low q X)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y))))
    (w : part q X ≠ 0) {e : ℂ} (n : e*e= -1) (s : std m ℂ * part q X=e • part q X) :
    part (q+p) X ≠ 0 := by
  intro z
  apply forced_edge c j v l h w n s
  simp [z,Orth,Balance]

theorem transverse_input (c : critical (input d Y) X) :
    Orth (input d Yᵀ) Xᵀ := by
  have t := transpose_branch c
  rw [input,transpose_add,show (datum (diagonal d))ᵀ=datum (diagonal d) from
    congrArg datum (diagonal_transpose d)] at t
  exact orth (balance_critical t)

theorem orth_subtract {K : Type} [Field K] {U B C : Mat m K} (b : Orth U B) (c : Orth U C) :
    Orth U (B-C) := by
  simp only [Orth,Balance,transpose_sub,Matrix.sub_mul,Matrix.mul_sub] at b c ⊢
  linear_combination (norm:=abel) b-c

/-- In a fixed eigenspace, the edge coefficient modulo the linear
orthogonality equations determines the entire leading matrix. -/
theorem edge_injective {Z : Mat m F} (c : critical (input d Y) X)
    (c' : critical (input d Y) Z) (j : low p Y) (v : 0<p) (l : low q X) (l' : low q Z)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y))))
    {e : ℂ} (n : e*e= -1) (s : std m ℂ * part q X=e • part q X)
    (s' : std m ℂ * part q Z=e • part q Z)
    (z : Orth (diagonal d) (part (q+p) (X-Z))ᵀ) : part q X=part q Z := by
  have r {T : Mat m F} (t : critical (input d Y) T) (k : low q T) :
      Orth (diagonal d) (part q T)ᵀ := by
    have m := transpose_branch t
    rw [input,transpose_add,show (datum (diagonal d))ᵀ=datum (diagonal d) from
      congrArg datum (diagonal_transpose d)] at m
    rw [← part_transpose]
    exact below_orth m j.tr k.tr (by linarith : q<q+p)
  have a : Orth (diagonal d) (part q (X-Z))ᵀ := by
    rw [part_sub,transpose_sub]
    exact orth_subtract (r c l) (r c' l')
  have b : Orth (input d Yᵀ) (X-Z)ᵀ := by
    rw [transpose_sub]
    exact orth_subtract (transverse_input c) (transverse_input c')
  have y : std m ℂ * part q (X-Z) = e • part q (X-Z) := by
    rw [part_sub,Matrix.mul_sub,s,s',smul_sub]
  rw [← part_transpose] at z
  have j₀ := orth_edge b j.tr (l.sub l').tr z
  rw [part_transpose,part_transpose] at j₀
  have w := double_balance n y h a j₀
  rw [part_sub] at w
  exact sub_eq_zero.mp w

#print axioms edge_injective
#print axioms forced_edge
#print axioms edge_ne

end SP03.Series.BoundaryRoute
end
