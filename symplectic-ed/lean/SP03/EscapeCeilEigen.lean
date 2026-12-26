module
public import SP03.EscapeCeilContact

/-! Strict separation at eigendirections. For these leads the mixed
ordinary Gram product vanishes at first order between any two branches
with the same leading term. -/
@[expose] public section
noncomputable section
namespace SP03.Series.EscapeCeil
open Matrix BoundaryRoute Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 1400000

variable {m : ℕ} {d : Idx m → ℂ} {e : ℂ} {W A : ComplexMat m}

private theorem diagonal_rigidity (a : AlgebraicIndependent ℚ d) (n : e*e = -1)
    (u : std m ℂ * (diagonal d * A) = e • (diagonal d * A))
    (b : A * std m ℂ = std m ℂ * A) : A = 0 := by
  have g : std m ℂ * diagonal d = diagonal (d ∘ Sum.swap) * std m ℂ := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    rcases i with i|i <;> rcases j with j|j <;>
      simp [std_blocks,Matrix.one_apply] <;> split_ifs <;> simp_all
  rw [← Matrix.mul_assoc,g,Matrix.mul_assoc] at u
  have k := congrArg (fun B => B * std m ℂ) u
  simp only [Matrix.mul_assoc,b,Matrix.smul_mul] at k
  rw [← Matrix.mul_assoc (std m ℂ),std_square,Matrix.neg_mul,Matrix.one_mul,Matrix.mul_neg] at k
  ext i j
  have y := congrArg (fun B => B i j) u
  have z := congrArg (fun B => B i j) k
  simp only [Matrix.diagonal_mul,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,
    Function.comp_apply, Matrix.zero_apply] at y z ⊢
  have h : d i*d i ≠ d i.swap*d i.swap := fun l =>
    (show i ≠ i.swap from by cases i <;> simp) ((Gauge.Plane.distinct_data a).2.1 l)
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linear_combination e * d i * y + d i.swap * z + d i * d i * A i j * n

/-- The mixed Gram matrix vanishes on the linearized cone at every
eigenlead, with no smoothness or projective rank hypothesis. -/
theorem mixed_zero (a : AlgebraicIndependent ℚ d) (n : e*e = -1)
    (s : std m ℂ * W = e • W) (o : Orth (diagonal d) Wᵀ)
    (f : Aᵀ * std m ℂ * W + Wᵀ * std m ℂ * A = 0)
    (g : Balance (Wᵀ * A + Aᵀ * W)) : Wᵀ * A = 0 := by
  have v : Wᵀ * std m ℂ = -(e • Wᵀ) := by
    have h := congrArg Matrix.transpose s
    rwa [transpose_mul,std_transpose,Matrix.mul_neg,transpose_smul,neg_eq_iff_eq_neg] at h
  have t : Aᵀ * W = Wᵀ * A := by
    rw [Matrix.mul_assoc Aᵀ,s,v,Matrix.mul_smul,Matrix.neg_mul,Matrix.smul_mul,
      ← sub_eq_add_neg,← smul_sub] at f
    exact sub_eq_zero.mp ((smul_eq_zero.mp f).resolve_left
      (left_ne_zero_of_mul (n.trans_ne (neg_ne_zero.mpr one_ne_zero))))
  rw [Balance,transpose_add,transpose_mul,transpose_mul,transpose_transpose,
    transpose_transpose,t,Matrix.add_mul,Matrix.mul_add] at g
  have r : Balance ((W*diagonal d)ᵀ-W*diagonal d) := by
    rw [transpose_mul,diagonal_transpose]
    rwa [Orth,transpose_transpose,diagonal_transpose] at o
  have k := congrArg Matrix.transpose (orbit_eigen n (A:=W*diagonal d)
    (by rw [← Matrix.mul_assoc,s,Matrix.smul_mul]) r)
  rw [transpose_mul,std_transpose,Matrix.neg_mul,transpose_neg,transpose_smul,
    neg_inj,transpose_mul,diagonal_transpose] at k
  apply diagonal_rigidity a n
  · rw [← Matrix.mul_assoc (diagonal d),← Matrix.mul_assoc,k,Matrix.smul_mul]
  ext i j
  have j' := congrArg (fun B => B i j) g
  simp only [Matrix.add_apply] at j'
  linear_combination j'/2

variable {p q r : ℚ} {X Y Z U : Mat m F}

theorem multiplier_drops (c : critical U X) (f : critical U Z)
    (u : low 0 U) (t : q < 0) (x : low q X) (z : low q Z) (b : low r (X-Z)) (v : q < r)
    (a : AlgebraicIndependent ℚ d) (n : e*e = -1)
    (s : std m ℂ * part q X = e • part q X) (o : Orth (diagonal d) (part q X)ᵀ) :
    part (q+r) (residual U X - residual U Z) = 0 := by
  have w : part q X = part q Z := sub_eq_zero.mp (by rw [← part_sub]; exact low_iff.mp b _ v)
  have l : (X-Z)ᵀ * std m F * X + Zᵀ * std m F * (X-Z) = 0 := by
    rw [transpose_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,
      show Xᵀ * std m F * X = _ from c.1,show Zᵀ * std m F * Z = _ from f.1]
    abel
  have k := congrArg (part (q+r)) l
  rw [part_add,part_mul (z.tr.right jlow) b,add_comm q r,part_mul (b.tr.right jlow) x,
    right_part z.tr jlow,right_part b.tr jlow,jpart,part_transpose,part_transpose,
    ← w,part_zero] at k
  have y : part (q+r) (residual U X - residual U Z) =
      -((part q X)ᵀ * part r (X-Z) + (part r (X-Z))ᵀ * part q X) * std m ℂ := by
    rw [multiplier_difference,right_part
      ((((u.mono t.le).sub z).tr.mul b).sub (by rw [add_comm]; exact b.tr.mul x)) jlow,
      part_sub,part_mul ((u.mono t.le).sub z).tr b,add_comm q r,part_mul b.tr x,
      part_transpose,part_sub,low_iff.mp u _ t,zero_sub,transpose_neg,Matrix.neg_mul,
      part_transpose,← w,jpart,neg_add]
    simp [sub_eq_add_neg]
  have g : skew (part (q+r) (residual U X - residual U Z)) := by
    rw [skew,← part_transpose,transpose_sub,show _ = _ from (polynomial_system.mp c).2,
      show _ = _ from (polynomial_system.mp f).2,part_sub,part_sub]
    ext i j
    simp [part,sub_eq_add_neg,add_comm]
  rw [y,Matrix.neg_mul,skew,transpose_neg,neg_inj] at g
  have m := mixed_zero a n s o k ((bal_skew _).mp g)
  have i := congrArg Matrix.transpose m
  rw [transpose_mul,transpose_transpose,transpose_zero] at i
  rw [y,m,i,add_zero,neg_zero,Matrix.zero_mul]

theorem strict_difference (c : critical (BoundaryRoute.input d Y) X)
    (f : critical (BoundaryRoute.input d Y) Z)
    (j : low p Y) (v : 0 < p) (b : low r (X-Z)) (w : part r (X-Z) ≠ 0)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y))))
    (t : q < 0) (x : low q X) (n : e*e = -1) (s : std m ℂ * part q X = e • part q X) :
    r < (p-q)/2 := by
  by_contra! l
  have d' : q < r := by linarith
  have z : low q Z := by
    simpa only [sub_sub_cancel] using x.sub (b.mono d'.le)
  have u : low 0 (BoundaryRoute.input d Y) := (datum_low _).add (j.mono v.le)
  have o := Ray.first_orth (transpose_branch c) u.tr x.tr
  rw [part_transpose,part_transpose,BoundaryRoute.input,part_add,part_data,low_iff.mp j _ v,
    add_zero,diagonal_transpose] at o
  have k := multiplier_drops c f u t x z b d' (h.comp Sum.inl Sum.inl_injective) n s o
  have y := first_difference c f j v b w h t.le x z
  apply secant_nonzero c f j v b w h
  rw [show r+p = (r+r)+(q+r) by linarith,
    part_mul ((b.tr.right jlow).mul b) (multiplier_low (u.mono t.le) x z b),k,Matrix.mul_zero]

theorem eigen_unique (c : critical (BoundaryRoute.input d Y) X)
    (f : critical (BoundaryRoute.input d Y) Z)
    (j : low p Y) (v : 0 < p)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat (part p Y))))
    (t : q < 0) (x : low q X) (n : e*e = -1) (s : std m ℂ * part q X = e • part q X)
    (agree : low ((p-q)/2) (X-Z)) : X = Z := by
  by_contra e
  obtain ⟨r,b,w⟩ := leading (sub_ne_zero.mpr e)
  exact w (low_iff.mp agree _ (strict_difference c f j v b w h t x n s))

#print axioms mixed_zero
#print axioms multiplier_drops
#print axioms strict_difference
#print axioms eigen_unique

end SP03.Series.EscapeCeil
end
