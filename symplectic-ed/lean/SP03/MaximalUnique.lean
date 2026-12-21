module
public import SP03.FirstDifference

/-! First-difference orthogonality on the Lagrangian stratum. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {H K V D A B U Z E : ComplexMat m}
    {X Y : Mat m F} {q : ℚ}

theorem trace_sharp (D : ComplexMat m) : (sharp D).trace = D.trace := by
  rw [sharp,trace_neg,trace_mul_cycle,std_square,neg_mul,one_mul,trace_neg,trace_transpose,neg_neg]

theorem trace_perp (s : sharp A = A) (t : sharp B = -B) : (A*B).trace=0 := by
  have k := trace_sharp (A*B)
  rw [sharp_mul,s,t,neg_mul,trace_neg,trace_mul_comm] at k
  exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp k.symm)

theorem normal_resolution (a : Mate H K) (n : Normal H V) :
    ∃ A B, sharp A=A ∧ sharp B=B ∧ V+V=A*H+H*B := by
  let A := V * sharp K + K * sharp V
  let B := sharp K * V + sharp V * K
  refine ⟨A,B,by simp [A,add_comm],by simp [B,add_comm],?_⟩
  have r := congrArg (V*·) a.right
  have l := congrArg (· * V) a.left
  rw [Matrix.mul_add,mul_one] at r
  rw [Matrix.add_mul,one_mul] at l
  unfold A B
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc V,Matrix.mul_assoc K,
    ← n.left,← Matrix.mul_assoc H (sharp V),← n.right,Matrix.mul_assoc V,
    ← Matrix.mul_assoc K,← Matrix.mul_assoc H]
  linear_combination (norm := abel) -r - l

theorem normal_orthogonal (a : Mate H K) (n : Normal H V)
    (l : sharp D*H + sharp H*D=0) (r : D*sharp H + H*sharp D=0) :
    (sharp D * V).trace = 0 := by
  obtain ⟨A,B,x,y,e⟩ := normal_resolution a n
  have j := trace_perp x (show sharp (H*sharp D) = -(H*sharp D) by
    rw [sharp_mul,sharp_sharp,eq_neg_of_add_eq_zero_left r])
  have k := trace_perp y (show sharp (sharp D*H) = -(sharp D*H) by
    rw [sharp_mul,sharp_sharp,eq_neg_of_add_eq_zero_right l])
  apply add_self_eq_zero.mp
  rw [← trace_add,← Matrix.mul_add,e,Matrix.mul_add,trace_add,
    ← Matrix.mul_assoc (sharp D) H,trace_mul_comm (sharp D * H),k,add_zero,
    trace_mul_comm,Matrix.mul_assoc,j]

theorem low.flip (h : low q X) : low q (flipJ X) := (jlow.left h).right jlow
theorem low.adj (h : low q X) : low q (sharp X) := h.tr.flip.neg

theorem part_flip (h : low q X) : part q (flipJ X) = flipJ (part q X) := by
  rw [flipJ,right_part (jlow.left h) jlow,left_part jlow h,jpart]; rfl

theorem part_adj (h : low q X) : part q (sharp X) = sharp (part q X) := by
  change part q (-flipJ Xᵀ) = _
  rw [part_neg,part_flip h.tr,part_transpose]; rfl

theorem same_gram {L : Type} [Field L] {X Y : Mat m L} (s : L) (u : Sp X) (v : Sp Y) :
    let A := flipJ (s • X)
    let B := flipJ (s • Y)
    sharp A*A=sharp B*B ∧ A*sharp A=B*sharp B := by
  have x := sharp_sp.mp (sp_flip u)
  have y := sharp_sp.mp (sp_flip v)
  simp only [flip_smul,sharp_smul,Matrix.mul_smul,Matrix.smul_mul,x,y,
    mul_eq_one_comm.mp x,mul_eq_one_comm.mp y,and_self]

theorem leading_tangent (x : over Z (scale X)) (y : over Z (scale Y))
    (sx : Sp X) (sy : Sp Y) (d : low q (scale X-scale Y)) :
    let D := flipJ (part q (scale X-scale Y))
    let H := flipJ Z
    sharp D*H+sharp H*D=0 ∧ D*sharp H+H*sharp D=0 := by
  let A := flipJ (scale X)
  let B := flipJ (scale Y)
  have g : sharp A*A=sharp B*B ∧ A*sharp A=B*sharp B := same_gram parameter sx sy
  have t : A-B = flipJ (scale X-scale Y) := by
    simp only [A,B,flipJ,Matrix.mul_sub,Matrix.sub_mul]
  have f : low q (A-B) := t.symm ▸ d.flip
  have l : low 0 A := x.1.flip
  have k : low 0 B := y.1.flip
  have p : part 0 A = flipJ Z := (part_flip x.1).trans (congrArg _ x.2)
  have w : part 0 B = flipJ Z := (part_flip y.1).trans (congrArg _ y.2)
  have r : part q (A-B) = flipJ (part q (scale X-scale Y)) := by rw [t,part_flip d]
  have e : sharp (A-B)*A + sharp B*(A-B)=0 := by
    rw [sharp_sub,Matrix.sub_mul,Matrix.mul_sub,g.1]; abel
  have u : (A-B)*sharp A + B*sharp (A-B)=0 := by
    rw [sharp_sub,Matrix.sub_mul,Matrix.mul_sub,g.2]; abel
  have e' := congrArg (part q) e
  have u' := congrArg (part q) u
  rw [part_add,right_part f.adj l,left_part k.adj f,part_adj f,part_adj k,p,w,r,part_zero] at e'
  rw [part_add,right_part f l.adj,left_part k f.adj,part_adj f,part_adj l,p,w,r,part_zero] at u'
  exact ⟨e',u'⟩

theorem maximal_unique (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z)
    (l : Z.rank = m) : Subsingleton (Above U Z) := by
  obtain ⟨K,k⟩ := maximal_mate c l
  constructor
  intro x y
  by_contra n
  obtain ⟨q,_,d,p⟩ := first_difference a x y n
  obtain ⟨r,t⟩ := leading_tangent
    ⟨integral_scale a x.property.1,x.property.2⟩ ⟨integral_scale a y.property.1,y.property.2⟩
    x.property.1.1 y.property.1.1 d
  have e := normal_orthogonal k (central_normal c) r t
  rw [sharp_flip,neg_mul,trace_neg,neg_eq_zero,← trace_transpose,transpose_mul,
    transpose_transpose] at e
  exact p e

end SP03.Series
end
